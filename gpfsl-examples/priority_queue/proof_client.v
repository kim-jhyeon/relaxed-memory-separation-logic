From iris.algebra Require Import excl_auth gset.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth gmap agree.

From gpfsl.lang Require Import notation.
From gpfsl.logic Require Import new_delete logatom invariants proofmode atomics.
From gpfsl.examples.priority_queue Require Import proof_priority_queue.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc.
From gpfsl.examples Require Import set_helper uniq_token.

Require Import iris.prelude.options.

Section Client.
  Context `{!noprolG Σ, !atomicG Σ, !queueG Σ, !omoGeneralG Σ, !appendOnlyLocG Σ, !uniqTokG Σ}.

  Implicit Types
    (E : history queue_event) (x q : loc).

  Local Notation iProp := (iProp Σ).
  Local Notation vProp := (vProp Σ).
  Local Open Scope nat_scope.
  Definition clN := nroot .@ "clN".
  Definition pq := priority_queue_impl Σ.

  Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
    destruct x : typeclass_instances.

  Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
    destruct x : typeclass_instances.

  Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
    destruct x : typeclass_instances.

  Definition prog  : expr :=
    (* Initialize the skiplist-based priority queue with key range (0, 4) and maximal level 5 *)
    let: "q" := pq.(queue_new) [ #0; #4; #5%nat] in
    (* Initialize a shared boolean variable *)
    let: "x" := new [ #1] in
    "x" <- #false;;
    Fork
      ( (* Insert `1` and `2` to the priority queue.
           New nodes for these values will have height=3, which can be randomly chosen between 0 to 5 *)
        pq.(queue_insert) ["q"; #5%nat; #1; #3%nat];;
        pq.(queue_insert) ["q"; #5%nat; #2; #3%nat];;
        (* This `removeMin` should return `1` *)
        let: "option" := pq.(removeMin) ["q"; #5%nat] in
        new_delete.delete [ #2; "option"];;
        (* Message passing via `x` *)
        "x" <-ʳᵉˡ #true);;(* || *)
                          (* || *) if: !ᵃᶜ "x"
                          (* || *) then
                          (* || *)    (* By the message passing, we can prove `option = Some(2)`
                          (* || *)       i.e., is_some = true, val = 2 *)
                          (* || *)    let: "option" := pq.(removeMin) ["q"; #5%nat] in
                          (* || *)    let: "is_some" := !"option" in
                          (* || *)    let: "val" := !("option" +ₗ #1) in
                          (* || *)    new_delete.delete [ #2; "option"];;
                          (* || *)    if: "is_some"
                          (* || *)    then "val"
                          (* || *)    else #(-1) (* Unreachable *)
                          (* || *) else #2.

  Definition clientInv γg γx γxs γu q x : vProp :=
    ∃ Ex omo mo uf Vb,
      OmoAuth γx γxs (1/2)%Qp Ex omo mo loc_interpretable ∗
      @{Vb} append_only_loc x γx uf swriter ∗
      ⌜ 1 ≤ length omo ≤ 2 ⌝ ∗

      (* Initial message written in `x` is `false` *)
      (∃ eV, OmoEinfo γx 0 eV ∗
        ⌜ omo_write_op omo !! 0 = Some 0 ∧ (loc_event_msg eV.(type)).1 = #false ⌝) ∗

      (* Case analysis on whether left thread wrote `x <- true` or not *)
      match omo_write_op omo !! 1 with
      | Some e =>
          (* Wrote `x <- true` *)
          ∃ eV Vm,
            OmoEinfo γx e eV ∗ ⌜ loc_event_msg eV.(type) = (#true, Vm) ⌝ ∗

            (* Right thread can take `Key` resources by returning unique token `UTok` *)
            ( UTok γu
            ∨ (∃ E₁ E₂ E₃,
                pq.(spec_priority_queue.Key) γg q 1 E₁ ∗ ⌜ length E₁ = 3 ⌝ ∗
                pq.(spec_priority_queue.Key) γg q 2 E₂ ∗ ⌜ length E₂ = 2 ⌝ ∗
                pq.(spec_priority_queue.Key) γg q 3 E₃ ∗ ⌜ length E₃ = 1 ⌝ ∗
                @{Vm} pq.(spec_priority_queue.SeenKey) clN γg q 1 {[2; 1; 0]} ∗
                @{Vm} pq.(spec_priority_queue.SeenKey) clN γg q 2 {[1; 0]} ∗

                (* Invariant on `E₁` *)
                ⌜ ∃ eV1 eV2 eV3,
                    E₁ = [eV1; eV2; eV3]
                  ∧ eV1.(type) = Init ∧ eV1.(eview) = {[0]}
                  ∧ eV2.(type) = Insert ∧ eV2.(eview) = {[1; 0]}
                  ∧ eV3.(type) = Delete ∧ eV3.(eview) = {[2; 1; 0]} ∧ eV3.(sync) ⊑ Vm ⌝ ∗

                (* Invariant on `E₂` *)
                ⌜ ∃ eV1 eV2,
                    E₂ = [eV1; eV2]
                  ∧ eV1.(type) = Init ∧ eV1.(eview) = {[0]}
                  ∧ eV2.(type) = Insert ∧ eV2.(eview) = {[1; 0]} ∧ eV2.(sync) ⊑ Vm ⌝ ∗

                (* Invariant on `E₃` *)
                ⌜ ∃ eV1, E₃ = [eV1] ∧ eV1.(type) = Init ⌝))
      | None =>
          (* Did not write `x <- true` yet *)
          emp
      end.

  Local Instance clientInv_objective γg γx γxs γu q x : Objective (clientInv γg γx γxs γu q x).
  Proof.
    have ? : ∀ γg l key E, Objective (pq.(spec_priority_queue.Key) γg l key E).
    { apply _. }
    apply _.
  Qed.

  Lemma interp_singleton e (eV : omo_event queue_event) st1 st2 :
    interp [(e, eV)] st1 st2 → step e eV st1 st2.
  Proof.
    intros H. inversion H. subst st0 st4.
    apply (f_equal length) in H0 as EQlen. rewrite app_length /= in EQlen.
    destruct eeVs; [|simpl in EQlen; lia].

    inversion H0. subst e0 eV0. clear H0.
    inversion H1; last first.
    { apply (f_equal length) in H0 as EQlen'.
      rewrite app_length /= in EQlen'. lia. }

    subst st st3. done.
  Qed.

  Lemma client_spec tid :
    {{{ True }}}
      prog @ tid; ⊤
    {{{ RET #2; True }}}.
  Proof using All.
    iIntros (Φ) "_ HΦ". rewrite /prog.

    (* Create a new queue object *)
    iDestruct (view_at_intro emp%I with "[]") as (V1) "[⊒V1 _]"; [done|].
    wp_apply (pq.(queue_new_spec) clN with "⊒V1"); [lia|].
    iIntros (γg q V2) "(#⊒V2 & %LeV1V2 & #ML & #KD & [Hγg₁ #⊒iM₁] & [Hγg₂ #⊒iM₂] & [Hγg₃ #⊒iM₃] & _)".
    rewrite (_: 0%nat + (0 + 1) = 1)%Z; [|lia].
    rewrite (_: 1%nat + (0 + 1) = 2)%Z; [|lia].
    rewrite (_: 2%nat + (0 + 1) = 3)%Z; [|lia].

    (* Initialize a shared boolean location `x` *)
    wp_let. wp_apply wp_new; [done|lia|done|].
    iIntros (x) "([†x|%] & x↦ & _)"; [|lia].
    iEval (rewrite own_loc_na_vec_singleton) in "x↦".
    wp_pures. wp_write. iApply fupd_wp.

    iMod (append_only_loc_cas_only_from_na_rel_cofinite ∅ with "⊒V2 x↦") as (γx γxs V3 eVx3)
      "(_ & #⊒V3 & Mx3● & [#⊒Mx3@V3 #⊒V2@V3] & omox3↦ & _ & #ex3✓eVx3 & [%eVx3EV _])"; [done|].
    iEval (rewrite view_at_unfold monPred_at_in) in "⊒V2@V3".
    iDestruct "⊒V2@V3" as %LeV2V3.
    iDestruct (cas_only_to_swriter with "Mx3● omox3↦") as "(Mx3● & omox3↦ & SW)".
    iDestruct (view_at_intro with "omox3↦") as (Vb3) "[#⊒Vb3 omox3↦]".

    (* Initialize the shared invariant *)
    iMod UTok_alloc as (γu) "Hγu".
    iMod (inv_alloc clN _ (clientInv γg γx γxs γu q x) with "[Mx3● omox3↦]") as "#Inv".
    { iNext. iFrame "Mx3● omox3↦". iSimpl. iFrame "ex3✓eVx3". iPureIntro.
      rewrite eVx3EV. split_and!; try done. lia. }

    iModIntro. wp_apply (wp_fork with "[Hγg₁ Hγg₂ Hγg₃ SW]"); [solve_ndisj|..].
    - (* Left thread *)
      iNext. iIntros (tid').
      (* Insert key=1 into the queue *)
      awp_apply (pq.(queue_insert_spec) with "⊒V3 ⊒iM₁ ML").
      { solve_ndisj. } { lia. }

      iAaccIntro with "Hγg₁".
      { iIntros "Hγg₁ !>". iFrame. }

      iIntros (b4 V4) "(#⊒V4 & Hγg₁ & #⊒M₁4 & %LeV3V4) !> _".
      iSimpl in "Hγg₁".

      (* Prove that insertion of key=1 is successful *)
      destruct b4; last first.
      { (* `b4 = false`. Derive contradiction *)
        iDestruct (pq.(spec_priority_queue.Key_Linearizable) with "Hγg₁") as %H.
        destruct H. simpl in XO.

        set eV1 := mkOmoEvent Init V2 {[0]}.
        set eV2 := mkOmoEvent (Lookup true) V4 {[1; 0]}.

        have EQ : xo = [(0, eV1); (1, eV2)].
        { destruct xo as [|y xo]; [done|].
          destruct y as [y z].
          rewrite fmap_cons /= in XO.
          inversion XO. subst y. clear XO. rename H1 into XO.

          have EQz : z = eV1.
          { eapply (Forall_lookup_1 _ _ 0) in EEVS_VALID_XO as H; [|done].
            inversion H. subst z. done. } subst z.

          destruct xo as [|y xo]; [done|].
          destruct y as [y z].
          rewrite fmap_cons /= in XO.
          inversion XO. subst y. clear XO. rename H1 into XO.
          destruct xo; [|done].

          have EQz : z = eV2.
          { eapply (Forall_lookup_1 _ _ 1) in EEVS_VALID_XO as H; [|done].
            inversion H. subst z. done. } subst z.

          done. }
        subst xo.

        (* Case analysis on possible permutations for the linearization order *)
        have CASE : lin = [(0, eV1); (1, eV2)] ∨ lin = [(1, eV2); (0, eV1)].
        { have IN1 : (0, eV1) ∈ lin.
          { rewrite elem_of_Permutation.
            exists [(1, eV2)]. done. }

          have IN2 : (1, eV2) ∈ lin.
          { rewrite elem_of_Permutation.
            exists [(0, eV1)].
            transitivity (reverse [(1, eV2); (0, eV1)]).
            - rewrite /reverse /rev_append. done.
            - apply reverse_Permutation. }

          rewrite elem_of_list_lookup in IN1. destruct IN1 as [i1 Hi1].
          apply lookup_lt_Some in Hi1 as LTi1.
          rewrite elem_of_list_lookup in IN2. destruct IN2 as [i2 Hi2].
          apply lookup_lt_Some in Hi2 as LTi2.

          have NEQi1i2 : i1 ≠ i2.
          { unfold not. intros EQ. subst i2. rewrite Hi1 in Hi2. inversion Hi2. }

          apply Permutation_length in LIN_PERM as LENlin. simpl in LENlin.
          destruct (decide (i1 = 0)) as [->|NZi1].
          - have EQi2 : i2 = 1 by lia. subst i2.

            destruct lin as [|y lin]; [done|]. inversion Hi1. subst y. clear Hi1.
            destruct lin as [|y lin]; [done|]. inversion Hi2. subst y. clear Hi2.
            destruct lin; [|done]. by left.
          - have EQi1 : i1 = 1 by lia. subst i1.
            have EQi2 : i2 = 0 by lia. subst i2.

            destruct lin as [|y lin]; [done|]. inversion Hi2. subst y. clear Hi2.
            destruct lin as [|y lin]; [done|]. inversion Hi1. subst y. clear Hi1.
            destruct lin; [|done]. by right. }

        destruct CASE as [-> | ->].
        - (* Violation of state transition system *)
          rewrite (_: [(0, eV1); (1, eV2)] = [(0, eV1)] ++ [(1, eV2)]) in INTERP_LIN;
            [|by clear; simplify_list_eq].
          rewrite interp_app in INTERP_LIN.
          destruct INTERP_LIN as [st' [Hl Hr]].

          apply interp_singleton in Hl, Hr.
          inversion Hl; try done. subst eV st'.
          inversion Hr; try done.
        - (* Validation of causality *)
          simpl in LHB_LIN.
          specialize (LHB_LIN 1 0 0 1 eV2) as H.
          have LE : 1 ≤ 0 by apply H; done. lia. }

      wp_seq.

      (* Insert key=2 into the queue *)
      awp_apply (pq.(queue_insert_spec) with "⊒V4 ⊒iM₂ ML").
      { solve_ndisj. } { lia. }

      iAaccIntro with "Hγg₂".
      { iIntros "Hγg₂ !>". iFrame. }

      iIntros (b5 V5) "(#⊒V5 & Hγg₂ & #⊒M₂5 & %LeV4V5) !> _".
      iSimpl in "Hγg₂".

      (* Prove that this insertion is successful *)
      destruct b5; last first.
      { (* Derive contradict *)
        iDestruct (pq.(spec_priority_queue.Key_Linearizable) with "Hγg₂") as %H.
        destruct H. simpl in XO.

        set eV1 := mkOmoEvent Init V2 {[0]}.
        set eV2 := mkOmoEvent (Lookup true) V5 {[1; 0]}.

        have EQ : xo = [(0, eV1); (1, eV2)].
        { destruct xo as [|y xo]; [done|].
          destruct y as [y z].
          rewrite fmap_cons /= in XO.
          inversion XO. subst y. clear XO. rename H1 into XO.

          have EQz : z = eV1.
          { eapply (Forall_lookup_1 _ _ 0) in EEVS_VALID_XO as H; [|done].
            inversion H. subst z. done. } subst z.

          destruct xo as [|y xo]; [done|].
          destruct y as [y z].
          rewrite fmap_cons /= in XO.
          inversion XO. subst y. clear XO. rename H1 into XO.
          destruct xo; [|done].

          have EQz : z = eV2.
          { eapply (Forall_lookup_1 _ _ 1) in EEVS_VALID_XO as H; [|done].
            inversion H. subst z. done. } subst z.

          done. }
        subst xo.

        (* Case analysis on possible permutations for the linearization order *)
        have CASE : lin = [(0, eV1); (1, eV2)] ∨ lin = [(1, eV2); (0, eV1)].
        { have IN1 : (0, eV1) ∈ lin.
          { rewrite elem_of_Permutation.
            exists [(1, eV2)]. done. }

          have IN2 : (1, eV2) ∈ lin.
          { rewrite elem_of_Permutation.
            exists [(0, eV1)].
            transitivity (reverse [(1, eV2); (0, eV1)]).
            - rewrite /reverse /rev_append. done.
            - apply reverse_Permutation. }

          rewrite elem_of_list_lookup in IN1. destruct IN1 as [i1 Hi1].
          apply lookup_lt_Some in Hi1 as LTi1.
          rewrite elem_of_list_lookup in IN2. destruct IN2 as [i2 Hi2].
          apply lookup_lt_Some in Hi2 as LTi2.

          have NEQi1i2 : i1 ≠ i2.
          { unfold not. intros EQ. subst i2. rewrite Hi1 in Hi2. inversion Hi2. }

          apply Permutation_length in LIN_PERM as LENlin. simpl in LENlin.
          destruct (decide (i1 = 0)) as [->|NZi1].
          - have EQi2 : i2 = 1 by lia. subst i2.

            destruct lin as [|y lin]; [done|]. inversion Hi1. subst y. clear Hi1.
            destruct lin as [|y lin]; [done|]. inversion Hi2. subst y. clear Hi2.
            destruct lin; [|done]. by left.
          - have EQi1 : i1 = 1 by lia. subst i1.
            have EQi2 : i2 = 0 by lia. subst i2.

            destruct lin as [|y lin]; [done|]. inversion Hi2. subst y. clear Hi2.
            destruct lin as [|y lin]; [done|]. inversion Hi1. subst y. clear Hi1.
            destruct lin; [|done]. by right. }

        destruct CASE as [-> | ->].
        - (* Violation of state transition system *)
          rewrite (_: [(0, eV1); (1, eV2)] = [(0, eV1)] ++ [(1, eV2)]) in INTERP_LIN;
            [|by clear; simplify_list_eq].
          rewrite interp_app in INTERP_LIN.
          destruct INTERP_LIN as [st' [Hl Hr]].

          apply interp_singleton in Hl, Hr.
          inversion Hl; try done. subst eV st'.
          inversion Hr; try done.
        - (* Validation of causality *)
          simpl in LHB_LIN.
          specialize (LHB_LIN 1 0 0 1 eV2) as H.
          have LE : 1 ≤ 0 by apply H; done. lia. }

      wp_seq.

      set kM6 : gmap Z eView := {[1%Z := {[1; 0]}; 2%Z := {[1; 0]}; 3%Z := {[0]}]}.
      iAssert ([∗ map] k↦M ∈ kM6, pq.(spec_priority_queue.SeenKey) clN γg q k M)%I
        with "[]" as "BIGkM6".
      { iApply big_sepM_insert; [done|]. iFrame "⊒M₁4".
        iApply big_sepM_insert; [done|]. iFrame "⊒M₂5".
        iApply big_sepM_singleton. iFrame "⊒iM₃". }

      set eV1 := mkOmoEvent Init V2 {[0]}.
      set eV4 := mkOmoEvent Insert V4 {[1; 0]}.
      set eV5 := mkOmoEvent Insert V5 {[1; 0]}.
      set kE6 : gmap Z (history queue_event) := {[1%Z := [eV1; eV4]; 2%Z := [eV1; eV5]; 3%Z := [eV1]]}.
      iAssert (⌜ dom kE6 = list_to_set (Zseq (0 + 1) (4 - 1)) ⌝ ∗
        [∗ map] k↦E ∈ kE6, pq.(spec_priority_queue.Key) γg q k E)%I
        with "[Hγg₁ Hγg₂ Hγg₃]" as "BIGkE6".
      { iSplitR.
        - iPureIntro. simpl.
          rewrite (_: 0%nat + (0 + 1) = 1)%Z; [|lia].
          rewrite (_: 1%nat + (0 + 1) = 2)%Z; [|lia].
          rewrite (_: 2%nat + (0 + 1) = 3)%Z; [|lia].
          subst kE6. rewrite !dom_insert_L dom_empty_L. set_solver-.
        - iApply big_sepM_insert; [done|]. iFrame "Hγg₁".
          iApply big_sepM_insert; [done|]. iFrame "Hγg₂".
          iApply big_sepM_singleton. iFrame "Hγg₃". }

      (* Execute `removeMin`. This should return `Some(1)` *)
      awp_apply (pq.(removeMin_spec) with "⊒V5 ML KD BIGkM6"); [solve_ndisj|..].
      { simpl. rewrite (_: 0%nat + (0 + 1) = 1)%Z; [|lia].
        rewrite (_: 1%nat + (0 + 1) = 2)%Z; [|lia].
        rewrite (_: 2%nat + (0 + 1) = 3)%Z; [|lia].
        subst kM6. rewrite !dom_insert_L dom_empty_L. set_solver-. }

      iAaccIntro with "BIGkE6".
      { iIntros "BIGkE6 !>". iFrame. }

      iIntros (n6 b6 k6) "CASEb6 !> (n6↦ & n6₁↦ & †n6)".

      (* Prove that we cannot add `Lookup false` event to the per-key history of key=1 *)
      iAssert (AddEvent pq.(spec_priority_queue.Key) pq.(spec_priority_queue.SeenKey)
        (Lookup false) clN γg q 1 [eV1; eV4] V5 kM6 → False)%I with "[]" as "Contra".
      { iIntros "Key".
        iDestruct "Key" as (M V6) "(_ & Key & _ & [%EQM _])". iSimpl in "Key".
        rewrite lookup_insert in EQM. inversion EQM. subst M. clear EQM.
        iEval (rewrite (_: {[2]} ∪ {[1; 0]} = {[2; 1; 0]}); [|set_solver-]) in "Key".

        set eV6 := mkOmoEvent (Lookup false) V6 {[2; 1; 0]}.
        iDestruct (pq.(spec_priority_queue.Key_Linearizable) with "Key") as %H.
        destruct H. simpl in XO.

        have EQ : xo = [(0, eV1); (1, eV4); (2, eV6)].
        { destruct xo as [|[y z] xo]; [done|].
          rewrite fmap_cons in XO. inversion XO. subst y. clear XO. rename H1 into XO.
          have EQz : z = eV1; [|subst z].
          { eapply (Forall_lookup_1 _ _ 0) in EEVS_VALID_XO as H; [|done].
            inversion H. subst z. done. }

          destruct xo as [|[y z] xo]; [done|].
          rewrite fmap_cons in XO. inversion XO. subst y. clear XO. rename H1 into XO.
          have EQz : z = eV4; [|subst z].
          { eapply (Forall_lookup_1 _ _ 1) in EEVS_VALID_XO as H; [|done].
            inversion H. subst z. done. }

          destruct xo as [|[y z] xo]; [done|].
          rewrite fmap_cons in XO. inversion XO. subst y. clear XO. rename H1 into XO.
          have EQz : z = eV6; [|subst z].
          { eapply (Forall_lookup_1 _ _ 2) in EEVS_VALID_XO as H; [|done].
            inversion H. subst z. done. }

          destruct xo; [|done]. done. }
        subst xo.

        have IN1 : (0, eV1) ∈ lin.
        { rewrite elem_of_Permutation.
          exists [(1, eV4); (2, eV6)]. done. }

        have IN2 : (1, eV4) ∈ lin.
        { rewrite elem_of_Permutation.
          exists [(0, eV1); (2, eV6)].
          transitivity [(0, eV1); (1, eV4); (2, eV6)]; [done|].
          apply Permutation_swap. }

        have IN3 : (2, eV6) ∈ lin.
        { rewrite elem_of_Permutation.
          exists [(1, eV4); (0, eV1)].
          transitivity (reverse [(2, eV6); (1, eV4); (0, eV1)]).
          - rewrite /reverse /rev_append. done.
          - apply reverse_Permutation. }

        rewrite elem_of_list_lookup in IN1. destruct IN1 as [i1 Hi1].
        apply lookup_lt_Some in Hi1 as LTi1.
        rewrite elem_of_list_lookup in IN2. destruct IN2 as [i2 Hi2].
        apply lookup_lt_Some in Hi2 as LTi2.
        rewrite elem_of_list_lookup in IN3. destruct IN3 as [i3 Hi3].
        apply lookup_lt_Some in Hi3 as LTi3.

        apply Permutation_length in LIN_PERM as LENlin. simpl in LENlin.

        have LTi1i2 : i1 < i2.
        { destruct (decide (i1 = i2)) as [<-|NEQi1i2].
          { rewrite Hi1 in Hi2. inversion Hi2. }

          have LEi1i2 : i1 ≤ i2.
          { eapply (LHB_LIN _ _ 0 1).
            - rewrite list_lookup_fmap Hi1. done.
            - rewrite list_lookup_fmap Hi2. done.
            - done.
            - set_solver-. }

          lia. }

        have LTi2i3 : i2 < i3.
        { destruct (decide (i2 = i3)) as [<-|NEQi2i3].
          { rewrite Hi2 in Hi3. inversion Hi3. }

          have LEi2i3 : i2 ≤ i3.
          { eapply (LHB_LIN _ _ 1 2).
            - rewrite list_lookup_fmap Hi2. done.
            - rewrite list_lookup_fmap Hi3. done.
            - done.
            - set_solver-. }

          lia. }

        have [EQ1 [EQ2 EQ3]] : i1 = 0 ∧ i2 = 1 ∧ i3 = 2 by lia.
        subst i1 i2 i3.

        have EQ : lin = [(0, eV1); (1, eV4); (2, eV6)].
        { destruct lin as [|y lin]; [done|].
          inversion Hi1. subst y. clear Hi1.

          destruct lin as [|y lin]; [done|].
          inversion Hi2. subst y. clear Hi2.

          destruct lin as [|y lin]; [done|].
          inversion Hi3. subst y. clear Hi3.

          destruct lin; [done|]. done. }
        subst lin.

        rewrite (_: [(0, eV1); (1, eV4); (2, eV6)] = [(0, eV1)] ++ [(1, eV4)] ++ [(2, eV6)])
          in INTERP_LIN; [|by clear; simplify_list_eq].
        rewrite interp_app in INTERP_LIN.
        destruct INTERP_LIN as [st1 [Hl Hr]].

        apply interp_singleton in Hl.
        inversion Hl; try done. subst eV st1. clear EVENT Hl.

        rewrite interp_app in Hr.
        destruct Hr as [st2 [Hl Hr]].

        apply interp_singleton in Hl.
        inversion Hl; try done. subst e eV V st2. clear EVENT SYNC Hl.

        apply interp_singleton in Hr.
        inversion Hr; try done. }

      destruct b6; last first.
      { (* `b6 = false`: This means `removeMin` returned `None`.
           Derive contradiction *)
        iDestruct (big_sepM_lookup _ _ 1%Z with "CASEb6") as "H".
        { rewrite lookup_insert. done. }

        by iDestruct ("Contra" with "H") as %?. }

      iDestruct "CASEb6" as "[%CONDk6 BIGkE6]".
      destruct (decide (k6 = 1%Z)) as [->|NEQk6]; last first.
      { (* Return value is `Some(k6)` where `k6 ≠ 1`. Derive contradiction *)
        iDestruct (big_sepM_lookup _ _ 1%Z with "BIGkE6") as "H".
        { rewrite lookup_insert. done. }

        iEval (rewrite decide_True; [|lia]) in "H".
        by iDestruct ("Contra" with "H") as %?. }

      iClear "Contra".
      iDestruct (big_sepM_delete _ _ 1%Z with "BIGkE6") as "[Hγg₁ BIGkE6]".
      { rewrite lookup_insert. done. }
      iSimpl in "Hγg₁".

      iDestruct (big_sepM_delete _ _ 2%Z with "BIGkE6") as "[Hγg₂ BIGkE6]".
      { rewrite lookup_delete_ne; [|lia]. rewrite lookup_insert_ne; [|lia].
        rewrite lookup_insert. done. }
      iSimpl in "Hγg₂".

      iDestruct (big_sepM_delete _ _ 3%Z with "BIGkE6") as "[Hγg₃ _]".
      { do 2 (rewrite lookup_delete_ne; [|lia]).
        do 2 (rewrite lookup_insert_ne; [|lia]).
        rewrite lookup_singleton. done. }
      iSimpl in "Hγg₃".

      iCombine "Hγg₁ ⊒M₂5 ⊒iM₃" as "RES".
      iDestruct (view_at_intro_incl with "RES ⊒V5") as (V6) "(#⊒V6 & %LeV5V6 & (Hγg₁@V6 & #⊒M₂6 & #⊒M₃6))".
      iDestruct "Hγg₁@V6" as (? V6') "(⊒V6'@V6 & Hγg₁ & #⊒M₁6 & [%EQM %LeV5V6'])".
      iEval (rewrite view_at_unfold monPred_at_in) in "⊒V6'@V6".
      iDestruct "⊒V6'@V6" as %LeV6'V6.
      iEval (rewrite view_at_objective_iff) in "Hγg₁".

      rewrite lookup_insert in EQM. inversion EQM. subst M. clear EQM.
      iEval (rewrite /= (_: {[2]} ∪ {[1; 0]} = {[2; 1; 0]}); [|set_solver-]) in "Hγg₁".
      iEval (rewrite /= (_: {[2]} ∪ {[1; 0]} = {[2; 1; 0]}); [|set_solver-]) in "⊒M₁6".
      set eV6 := mkOmoEvent Delete V6' {[2; 1; 0]}.

      iAssert (n6 ↦∗ [ #true; #1])%I with "[n6↦ n6₁↦]" as "n6↦".
      { rewrite own_loc_na_vec_cons own_loc_na_vec_singleton shift_0. iFrame. }

      wp_let.
      wp_apply (wp_delete with "[$n6↦ †n6]"); [solve_ndisj|simpl in *;lia|..].
      { iLeft. simpl. rewrite (_: Z.to_nat 2 = 2); [|lia]. iFrame. }

      iIntros "_". wp_pures.

      (* Inv access *)
      iInv "Inv" as "H" "Hclose".
      iDestruct "H" as (Ex7 omo7 mo7 uf7 Vb7) "(>Mx7● & >omox7↦ & _ & >Hinit & _)".
      iDestruct (OmoAuth_swriter_token_agree_obj_2 with "Mx7● omox7↦ SW") as %EQwr7.
      iEval (rewrite EQwr7) in "SW".
      iDestruct (view_at_elim with "⊒V3 ⊒Mx3@V3") as "⊒Mx3".

      wp_apply (append_only_loc_release_write _ _ _ _ _ _ _ _ _ _ _ _ _ emp%I
        with "[$Mx7● $omox7↦ $SW $⊒Mx3 $⊒V6]"); [solve_ndisj|done|..].

      iIntros (V7 eVx7 ex3 eVx3') "((%LASTex3 & %LeV6V7 & %NEqV6V7 & %eVx7EV & %eVx7SYNC) &
        #⊒V7 & Mx7● & _ & #ex3✓eVx3' & #ex7✓eVx7 & [SW _] & omox7↦)".
      rewrite -EQwr7 in LASTex3. inversion LASTex3. subst ex3. clear LASTex3.
      iDestruct (OmoEinfo_agree with "ex3✓eVx3 ex3✓eVx3'") as %<-. iClear "ex3✓eVx3'".

      (* Close the invariant *)
      iMod ("Hclose" with "[-]") as "_".
      { iNext. repeat iExists _. iFrame "Mx7● omox7↦".
        rewrite omo_append_w_write_op omo_append_w_length. iSplitR; last iSplitL "Hinit".
        - iPureIntro. rewrite omo_write_op_length -EQwr7 /=. lia.
        - iDestruct "Hinit" as (?) "[$ [%Hlookup %EV]]". iPureIntro. split; [|done].
          rewrite lookup_app_l; [done|]. rewrite -EQwr7 /=. lia.
        - rewrite lookup_app_r; [|by rewrite -EQwr7 /=; lia].
          iEval (rewrite -EQwr7 /=).
          repeat iExists _. iFrame "ex7✓eVx7". iSplitR; [iPureIntro; rewrite eVx7EV; done|].
          iRight. repeat iExists _. iFrame "Hγg₁ Hγg₂ Hγg₃ ⊒M₁6 ⊒M₂6". iPureIntro.
          simpl. split_and!; try done.
          + do 3 eexists. split_and!; try done. solve_lat.
          + do 2 eexists. split_and!; try done. solve_lat.
          + eexists. split_and!; try done. }

      iModIntro. done.
    - (* Right thread *)
      iIntros "_". wp_seq. wp_bind (!ᵃᶜ _)%E.

      (* Inv access *)
      iInv "Inv" as "H" "Hclose".
      iDestruct "H" as (Ex4 omo4 mo4 uf4 Vb4) "(>Mx4● & >omox4↦ & >%LENomo4 & >Hinit & Hres)".
      iDestruct (view_at_elim with "⊒V3 ⊒Mx3@V3") as "⊒Mx3".

      wp_apply (append_only_loc_acquire_read with "[$Mx4● $⊒Mx3 $omox4↦ $⊒V3]"); [solve_ndisj|].
      iIntros (el4 genl4 vl4 Vl4 V4 eVl4 eVln4)
        "(Pures & Mx4● & _ & #UBl4 & #el4✓eVl4 & _ & #el4=eln4 & #⊒V4 & #⊒Ml4@V4 & omox4↦)".
      iDestruct "Pures" as %(Eqgenl4 & eVl4EV & LeV3Vl4V4 & eVln4EV & eVln4SYNC).

      (* Case analysis on the value we read *)
      destruct (decide (genl4 = 0)) as [->|NZgenl4].
      { (* We read `false` *)
        iAssert (⌜ vl4 = #false ⌝)%I with "[-]" as %->.
        { iDestruct "Hinit" as (?) "[EINFO [%EQ %EV]]".
          rewrite Eqgenl4 in EQ. inversion EQ. subst el4. clear EQ.
          iDestruct (OmoEinfo_agree with "el4✓eVl4 EINFO") as %<-. iClear "EINFO".
          rewrite eVl4EV /= in EV. subst vl4. done. }

        (* Close the invariant *)
        iMod ("Hclose" with "[-HΦ]") as "_".
        { iNext. repeat iExists _. iFrame "Mx4● omox4↦".
          rewrite omo_insert_r_write_op omo_insert_r_length.
          iFrame "Hinit Hres". iPureIntro. lia. }

        iModIntro. wp_pures. by iApply "HΦ". }

      (* We read `true`. Take per-key resources from the invariant *)
      have EQ : genl4 = 1; [|subst genl4].
      { apply lookup_lt_Some in Eqgenl4 as LT.
        rewrite -omo_write_op_length in LT. lia. }

      iEval (rewrite Eqgenl4) in "Hres".
      iDestruct "Hres" as (??) "(EINFO & %EV & RES)".
      iDestruct (OmoEinfo_agree with "el4✓eVl4 EINFO") as %<-. iClear "EINFO".
      rewrite eVl4EV in EV. inversion EV. subst vl4 Vm. clear EV.

      iDestruct "RES" as "[Hγu'|RES]".
      { by iDestruct (UTok_unique with "Hγu Hγu'") as %?. }

      iDestruct "RES" as (E₁ E₂ E₃) "(Hγg₁ & %LENE₁ & Hγg₂ & %LENE₂ & Hγg₃ & %LENE₃ &
        #⊒M₁@Vl4 & #⊒M₂@Vl4 & %VALE₁ & %VALE₂ & %VALE₃)".

      (* Close the invariant *)
      iMod ("Hclose" with "[Mx4● omox4↦ Hinit Hγu]") as "_".
      { iNext. repeat iExists _. iFrame "Mx4● omox4↦".
        rewrite omo_insert_r_write_op omo_insert_r_length. iFrame "Hinit".
        iSplitR; [iPureIntro; lia|].

        iEval (rewrite Eqgenl4).
        repeat iExists _. iFrame "el4✓eVl4". iSplitR; [iPureIntro; rewrite eVl4EV; done|].
        iLeft. iFrame "Hγu". }

      iModIntro. wp_if.

      set kM5 : gmap Z eView := {[1%Z := {[2; 1; 0]}; 2%Z := {[1; 0]}; 3%Z := {[0]}]}.
      iAssert ([∗ map] k↦M ∈ kM5, pq.(spec_priority_queue.SeenKey) clN γg q k M)%I
        with "[]" as "BIGkM5".
      { iApply big_sepM_insert; [done|].
        iDestruct (view_at_mono_2 _ V4 with "⊒M₁@Vl4") as "⊒M₁@V4"; [solve_lat|].
        iDestruct (view_at_elim with "⊒V4 ⊒M₁@V4") as "$".
        iApply big_sepM_insert; [done|].
        iDestruct (view_at_mono_2 _ V4 with "⊒M₂@Vl4") as "⊒M₂@V4"; [solve_lat|].
        iDestruct (view_at_elim with "⊒V4 ⊒M₂@V4") as "$".
        iApply big_sepM_singleton. iFrame "⊒iM₃". }

      set kE5 : gmap Z (history queue_event) := {[1%Z := E₁; 2%Z := E₂; 3%Z := E₃]}.
      iAssert (⌜ dom kE5 = list_to_set (Zseq (0 + 1) (4 - 1)) ⌝ ∗
        [∗ map] k↦E ∈ kE5, pq.(spec_priority_queue.Key) γg q k E)%I
        with "[Hγg₁ Hγg₂ Hγg₃]" as "BIGkE5".
      { iSplitR.
        - iPureIntro. simpl.
          rewrite (_: 0%nat + (0 + 1) = 1)%Z; [|lia].
          rewrite (_: 1%nat + (0 + 1) = 2)%Z; [|lia].
          rewrite (_: 2%nat + (0 + 1) = 3)%Z; [|lia].
          subst kE5. rewrite !dom_insert_L dom_empty_L. set_solver-.
        - iApply big_sepM_insert; [done|]. iFrame "Hγg₁".
          iApply big_sepM_insert; [done|]. iFrame "Hγg₂".
          iApply big_sepM_singleton. iFrame "Hγg₃". }


      (* Execute `removeMin`. This should return `Some(2)` *)
      awp_apply (pq.(removeMin_spec) with "⊒V4 ML KD BIGkM5"); [solve_ndisj|..].
      { simpl. rewrite (_: 0%nat + (0 + 1) = 1)%Z; [|lia].
        rewrite (_: 1%nat + (0 + 1) = 2)%Z; [|lia].
        rewrite (_: 2%nat + (0 + 1) = 3)%Z; [|lia].
        subst kM5. rewrite !dom_insert_L dom_empty_L. set_solver-. }

      iAaccIntro with "BIGkE5".
      { iIntros "BIGkE5 !>". iFrame. }

      iIntros (n5 b5 k5) "CASEb5 !> (n5↦ & n5₁↦ & †n5)".

      (* Prove that we cannot insert `Delete` event to the per-key history of key=1 *)
      iAssert (AddEvent pq.(spec_priority_queue.Key) pq.(spec_priority_queue.SeenKey)
        Delete clN γg q 1 E₁ V4 kM5 → False)%I with "[]" as "Contra1".
      { iIntros "Key".

        iDestruct "Key" as (M V5) "(_ & Key & _ & [%EQM _])". iSimpl in "Key".
        rewrite lookup_insert in EQM. inversion EQM. subst M. clear EQM.
        iEval (rewrite LENE₁ (_: {[3]} ∪ {[2; 1; 0]} = {[3; 2; 1; 0]}); [|set_solver-]) in "Key".

        destruct VALE₁ as (eV1 & eV2 & eV3 & -> & eV1EV & eV1EVIEW & eV2EV &
          eV2EVIEW & eV3EV & eV3EVIEW & LeeV3Vl4).
        iSimpl in "Key".

        set eV4 := mkOmoEvent Delete V5 {[3; 2; 1; 0]}.
        iDestruct (pq.(spec_priority_queue.Key_Linearizable) with "Key") as %H.
        destruct H. simpl in XO.

        have EQ : xo = [(0, eV1); (1, eV2); (2, eV3); (3, eV4)].
        { destruct xo as [|[y z] xo]; [done|].
          rewrite fmap_cons in XO. inversion XO. subst y. clear XO. rename H1 into XO.

          have EQ : z = eV1; [|subst z].
          { eapply (Forall_lookup_1 _ _ 0) in EEVS_VALID_XO as H; [|done].
            inversion H. subst z. done. }

          destruct xo as [|[y z] xo]; [done|].
          rewrite fmap_cons in XO. inversion XO. subst y. clear XO. rename H1 into XO.

          have EQ : z = eV2; [|subst z].
          { eapply (Forall_lookup_1 _ _ 1) in EEVS_VALID_XO as H; [|done].
            inversion H. subst z. done. }

          destruct xo as [|[y z] xo]; [done|].
          rewrite fmap_cons in XO. inversion XO. subst y. clear XO. rename H1 into XO.

          have EQ : z = eV3; [|subst z].
          { eapply (Forall_lookup_1 _ _ 2) in EEVS_VALID_XO as H; [|done].
            inversion H. subst z. done. }

          destruct xo as [|[y z] xo]; [done|].
          rewrite fmap_cons in XO. inversion XO. subst y. clear XO. rename H1 into XO.

          have EQ : z = eV4; [|subst z].
          { eapply (Forall_lookup_1 _ _ 3) in EEVS_VALID_XO as H; [|done].
            inversion H. subst z. done. }

          destruct xo; [|done]. done. }
        subst xo.

        have IN1 : (0, eV1) ∈ lin.
        { rewrite elem_of_Permutation.
          exists [(1, eV2); (2, eV3); (3, eV4)]. done. }

        have IN2 : (1, eV2) ∈ lin.
        { rewrite elem_of_Permutation.
          exists [(0, eV1); (2, eV3); (3, eV4)].
          transitivity [(0, eV1); (1, eV2); (2, eV3); (3, eV4)]; [done|].
          apply Permutation_swap. }

        have IN3 : (2, eV3) ∈ lin.
        { rewrite elem_of_Permutation.
          exists [(0, eV1); (1, eV2); (3, eV4)].
          transitivity [(0, eV1); (1, eV2); (2, eV3); (3, eV4)]; [done|].
          transitivity [(0, eV1); (2, eV3); (1, eV2); (3, eV4)]; [|apply Permutation_swap].
          apply Permutation_skip, Permutation_swap. }

        have IN4 : (3, eV4) ∈ lin.
        { rewrite elem_of_Permutation.
          exists [(2, eV3); (1, eV2); (0, eV1)].
          transitivity (reverse [(3, eV4); (2, eV3); (1, eV2); (0, eV1)]).
          - rewrite /reverse /rev_append. done.
          - apply reverse_Permutation. }

        rewrite elem_of_list_lookup in IN1. destruct IN1 as [i1 Hi1].
        apply lookup_lt_Some in Hi1 as LTi1.
        rewrite elem_of_list_lookup in IN2. destruct IN2 as [i2 Hi2].
        apply lookup_lt_Some in Hi2 as LTi2.
        rewrite elem_of_list_lookup in IN3. destruct IN3 as [i3 Hi3].
        apply lookup_lt_Some in Hi3 as LTi3.
        rewrite elem_of_list_lookup in IN4. destruct IN4 as [i4 Hi4].
        apply lookup_lt_Some in Hi4 as LTi4.

        apply Permutation_length in LIN_PERM as LENlin.
        simpl in LENlin.

        have LTi1i2 : i1 < i2.
        { destruct (decide (i1 = i2)) as [<-|NEQi1i2].
          { rewrite Hi1 in Hi2. inversion Hi2. }

          have LEi1i2 : i1 ≤ i2.
          { eapply (LHB_LIN _ _ 0 1).
            - rewrite list_lookup_fmap Hi1. done.
            - rewrite list_lookup_fmap Hi2. done.
            - done.
            - rewrite eV2EVIEW. set_solver-. }

          lia. }

        have LTi2i3 : i2 < i3.
        { destruct (decide (i2 = i3)) as [<-|NEQi2i3].
          { rewrite Hi2 in Hi3. inversion Hi3. }

          have LEi2i3 : i2 ≤ i3.
          { eapply (LHB_LIN _ _ 1 2).
            - rewrite list_lookup_fmap Hi2. done.
            - rewrite list_lookup_fmap Hi3. done.
            - done.
            - rewrite eV3EVIEW. set_solver-. }

          lia. }

        have LTi3i4 : i3 < i4.
        { destruct (decide (i3 = i4)) as [<-|NEQi3i4].
          { rewrite Hi3 in Hi4. inversion Hi4. }

          have LEi3i4 : i3 ≤ i4.
          { eapply (LHB_LIN _ _ 2 3).
            - rewrite list_lookup_fmap Hi3. done.
            - rewrite list_lookup_fmap Hi4. done.
            - done.
            - set_solver-. }

          lia. }

        have [EQ1 [EQ2 [EQ3 EQ4]]] : i1 = 0 ∧ i2 = 1 ∧ i3 = 2 ∧ i4 = 3 by lia.
        subst i1 i2 i3 i4.

        have EQ : lin = [(0, eV1); (1, eV2); (2, eV3); (3, eV4)].
        { destruct lin as [|y lin]; [done|].
          inversion Hi1. subst y. clear Hi1.

          destruct lin as [|y lin]; [done|].
          inversion Hi2. subst y. clear Hi2.

          destruct lin as [|y lin]; [done|].
          inversion Hi3. subst y. clear Hi3.

          destruct lin as [|y lin]; [done|].
          inversion Hi4. subst y. clear Hi4.

          destruct lin; [done|]. done. }
        subst lin.

        rewrite (_: [(0, eV1); (1, eV2); (2, eV3); (3, eV4)] =
          [(0, eV1)] ++ [(1, eV2)] ++ [(2, eV3)] ++ [(3, eV4)]) in INTERP_LIN; [|by clear; simplify_list_eq].

        apply interp_app in INTERP_LIN.
        destruct INTERP_LIN as [st' [Hl Hr]].
        apply interp_singleton in Hl.
        inversion Hl; rewrite eV1EV in EVENT; try done.
        subst st' eV. clear EVENT Hl.

        apply interp_app in Hr.
        destruct Hr as [st' [Hl Hr]].
        apply interp_singleton in Hl.
        inversion Hl; rewrite eV2EV in EVENT; try done.
        subst e eV V st'. clear Hl SYNC EVENT.

        apply interp_app in Hr.
        destruct Hr as [st' [Hl Hr]].
        apply interp_singleton in Hl.
        inversion Hl; rewrite eV3EV in EVENT; try done.
        subst e eV V st'. clear Hl SYNC EVENT.

        apply interp_singleton in Hr.
        inversion Hr; try done. }

      (* Prove that we cannot insert `Lookup false` to the per-key history of key=2 *)
      iAssert (AddEvent pq.(spec_priority_queue.Key) pq.(spec_priority_queue.SeenKey)
        (Lookup false) clN γg q 2 E₂ V4 kM5 → False)%I with "[]" as "Contra2".
      { iIntros "Key".

        iDestruct "Key" as (M V5) "(_ & Key & _ & [%EQM _])". iSimpl in "Key".
        rewrite lookup_insert_ne in EQM; [|lia].
        rewrite lookup_insert in EQM. inversion EQM. subst M. clear EQM.
        iEval (rewrite LENE₂ (_: {[2]} ∪ {[1; 0]} = {[2; 1; 0]}); [|set_solver-]) in "Key".

        destruct VALE₂ as (eV1 & eV2 & -> & eV1EV & eV1EVIEW & eV2EV & eV2EVIEW & LeeV2Vl4).
        iSimpl in "Key".

        set eV3 := mkOmoEvent (Lookup false) V5 {[2; 1; 0]}.
        iDestruct (pq.(spec_priority_queue.Key_Linearizable) with "Key") as %H.
        destruct H. simpl in XO.

        have EQ : xo = [(0, eV1); (1, eV2); (2, eV3)].
        { destruct xo as [|[y z] xo]; [done|].
          rewrite fmap_cons in XO. inversion XO. subst y. clear XO. rename H1 into XO.

          have EQ : z = eV1; [|subst z].
          { eapply (Forall_lookup_1 _ _ 0) in EEVS_VALID_XO as H; [|done].
            inversion H. subst z. done. }

          destruct xo as [|[y z] xo]; [done|].
          rewrite fmap_cons in XO. inversion XO. subst y. clear XO. rename H1 into XO.

          have EQ : z = eV2; [|subst z].
          { eapply (Forall_lookup_1 _ _ 1) in EEVS_VALID_XO as H; [|done].
            inversion H. subst z. done. }

          destruct xo as [|[y z] xo]; [done|].
          rewrite fmap_cons in XO. inversion XO. subst y. clear XO. rename H1 into XO.

          have EQ : z = eV3; [|subst z].
          { eapply (Forall_lookup_1 _ _ 2) in EEVS_VALID_XO as H; [|done].
            inversion H. subst z. done. }

          destruct xo; [|done]. done. }
        subst xo.

        have IN1 : (0, eV1) ∈ lin.
        { rewrite elem_of_Permutation.
          exists [(1, eV2); (2, eV3)]. done. }

        have IN2 : (1, eV2) ∈ lin.
        { rewrite elem_of_Permutation.
          exists [(0, eV1); (2, eV3)].
          transitivity [(0, eV1); (1, eV2); (2, eV3)]; [done|].
          apply Permutation_swap. }

        have IN3 : (2, eV3) ∈ lin.
        { rewrite elem_of_Permutation.
          exists [(1, eV2); (0, eV1)].
          transitivity (reverse [(2, eV3); (1, eV2); (0, eV1)]).
          - rewrite /reverse /rev_append. done.
          - apply reverse_Permutation. }

        rewrite elem_of_list_lookup in IN1. destruct IN1 as [i1 Hi1].
        apply lookup_lt_Some in Hi1 as LTi1.
        rewrite elem_of_list_lookup in IN2. destruct IN2 as [i2 Hi2].
        apply lookup_lt_Some in Hi2 as LTi2.
        rewrite elem_of_list_lookup in IN3. destruct IN3 as [i3 Hi3].
        apply lookup_lt_Some in Hi3 as LTi3.

        apply Permutation_length in LIN_PERM as LENlin.
        simpl in LENlin.

        have LTi1i2 : i1 < i2.
        { destruct (decide (i1 = i2)) as [<-|NEQi1i2].
          { rewrite Hi1 in Hi2. inversion Hi2. }

          have LEi1i2 : i1 ≤ i2.
          { eapply (LHB_LIN _ _ 0 1).
            - rewrite list_lookup_fmap Hi1. done.
            - rewrite list_lookup_fmap Hi2. done.
            - done.
            - rewrite eV2EVIEW. set_solver-. }

          lia. }

        have LTi2i3 : i2 < i3.
        { destruct (decide (i2 = i3)) as [<-|NEQi2i3].
          { rewrite Hi2 in Hi3. inversion Hi3. }

          have LEi2i3 : i2 ≤ i3.
          { eapply (LHB_LIN _ _ 1 2).
            - rewrite list_lookup_fmap Hi2. done.
            - rewrite list_lookup_fmap Hi3. done.
            - done.
            - set_solver-. }

          lia. }

        have [EQ1 [EQ2 EQ3]] : i1 = 0 ∧ i2 = 1 ∧ i3 = 2 by lia.
        subst i1 i2 i3.

        have EQ : lin = [(0, eV1); (1, eV2); (2, eV3)].
        { destruct lin as [|y lin]; [done|].
          inversion Hi1. subst y. clear Hi1.

          destruct lin as [|y lin]; [done|].
          inversion Hi2. subst y. clear Hi2.

          destruct lin as [|y lin]; [done|].
          inversion Hi3. subst y. clear Hi3.

          destruct lin; [done|]. done. }
        subst lin.

        rewrite (_: [(0, eV1); (1, eV2); (2, eV3)] =
          [(0, eV1)] ++ [(1, eV2)] ++ [(2, eV3)]) in INTERP_LIN; [|by clear; simplify_list_eq].

        apply interp_app in INTERP_LIN.
        destruct INTERP_LIN as [st' [Hl Hr]].
        apply interp_singleton in Hl.
        inversion Hl; rewrite eV1EV in EVENT; try done.
        subst st' eV. clear EVENT Hl.

        apply interp_app in Hr.
        destruct Hr as [st' [Hl Hr]].
        apply interp_singleton in Hl.
        inversion Hl; rewrite eV2EV in EVENT; try done.
        subst e eV V st'. clear Hl SYNC EVENT.

        apply interp_singleton in Hr.
        inversion Hr; try done. }

      destruct b5; last first.
      { (* Derive contradiction *)
        iDestruct (big_sepM_lookup _ _ 2%Z with "CASEb5") as "Key".
        { rewrite lookup_insert_ne; [|lia].
          rewrite lookup_insert. done. }

        by iDestruct ("Contra2" with "Key") as %?. }

      iDestruct "CASEb5" as "[%CONDk5 BIGkE5]".
      destruct (decide (k5 = 1%Z)) as [->|NEQk5].
      { (* Derive contradiction *)
        iDestruct (big_sepM_lookup _ _ 1%Z with "BIGkE5") as "Key".
        { rewrite lookup_insert. done. }

        by iDestruct ("Contra1" with "Key") as %?. }

      destruct (decide (k5 = 2%Z)) as [->|NEQk5']; last first.
      { have EQ : k5 = 3%Z by lia. subst k5.
        iDestruct (big_sepM_lookup _ _ 2%Z with "BIGkE5") as "Key".
        { rewrite lookup_insert_ne; [|lia].
          rewrite lookup_insert. done. }

        by iDestruct ("Contra2" with "Key") as %?. }

      iEval (rewrite shift_0) in "n5↦".
      wp_pures. wp_read. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_let.

      iAssert (n5 ↦∗ [ #true; #2])%I with "[n5↦ n5₁↦]" as "n5↦".
      { rewrite own_loc_na_vec_cons own_loc_na_vec_singleton. iFrame. }

      wp_apply (wp_delete with "[$n5↦ †n5]"); [solve_ndisj|simpl in *;lia|..].
      { iLeft. simpl. rewrite (_: Z.to_nat 2 = 2); [|lia]. iFrame. }

      iIntros "_". wp_pures. by iApply "HΦ".
  Qed.

End Client.
