From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.priority_queue Require Import spec_priority_queue code_priority_queue proof_queue_def_lemma.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc reachability.

Local Instance frame_exist_instantiate_disabled :
  FrameInstantiateExistDisabled := {}.

Section Queue_new.
Context `{!noprolG Σ, !atomicG Σ, !queueG Σ}.

Local Notation iProp := (iProp Σ).
Local Notation vProp := (vProp Σ).

Implicit Types
  (γg γk γs γks γkn γr γl γls γkg γgl γp γw γa γgn γm γms γmw : gname) (lb ub keyv : Z) (l node : loc) (nodes : gset gname)
  (kS : gmap Z (gname * gname * (history queue_event) * omoT * list per_key_state)) (kM : gmap Z eView)
  (kN : gmap Z (gname * gname)) (LP : list loc) (LPN : gset loc)
  (E : history queue_event) (Ed : history unit) (El : history loc_event) (eVl : omo_event loc_event)
  (GL : list (gname * per_key_state)) (OL : list ((Z * (gname * gname)) * (gname * gname)))
  (NG : gmap loc gname) (Glvl : list (gname * gname * gname)) (ML TL : nat).

Local Open Scope nat_scope.

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Lemma queue_new_spec :
  node_alloc_spec' →
  queue_new_spec' code_priority_queue.queue_new Key SeenKey MaxLevel KeyDomain.
Proof.
  intros node_alloc_spec N tid lb ub ML V0 LTlbub. iIntros (Φ) "#⊒V0 HΦ".
  wp_lam. wp_apply node_alloc_spec; [done|].
  iIntros (lh nxtlh) "(lh↦ & lh₁↦ & lh₂↦ & lh₃↦ & nxtlh↦ & †lh & †nxtlh & HMlh & HMlh₃)".

  wp_let. wp_apply node_alloc_spec; [done|].
  iIntros (lt nxtlt) "(lt↦ & lt₁↦ & lt₂↦ & lt₃↦ & nxtlt↦ & †lt & †nxtlt & HMlt & HMlt₃)".
  wp_let. wp_apply wp_fupd.

  (* Prepare loop invariant for `skiplist_head_init` *)
  iAssert (∃ (lvl : nat), nxtlh ↦∗ (repeat #lt lvl ++ repeat #null (ML + 1 - lvl)) ∗ ⌜ lvl = 0 ⌝)%I
    with "[nxtlh↦]" as (lvl) "[nxtlh↦ %EQlvl]".
  { iExists 0. simpl. rewrite Nat.sub_0_r. iFrame. done. }
  have LElvl : lvl ≤ ML + 1 by lia.
  rewrite (_: LitInt 0 = LitInt lvl); [|by subst lvl].
  clear EQlvl.

  iLöb as "IH" forall (lvl LElvl). wp_pures.
  destruct (le_lt_dec lvl ML) as [LElvlML|LTMLlvl].
  { rewrite bool_decide_false; [|lia].
    wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read.
    wp_pures. rewrite (_: Z.to_nat (Z.of_nat lvl) = lvl); [|lia].
    rewrite own_loc_na_vec_app.
    iDestruct "nxtlh↦" as "[nxtlh↦l nxtlh↦r]".
    rewrite repeat_length (_: ML + 1 - lvl = S (ML - lvl)); [|lia]. simpl.
    rewrite own_loc_na_vec_cons.
    iDestruct "nxtlh↦r" as "[nxtlh↦ nxtlh↦r]".

    wp_write. wp_op.
    iCombine "nxtlh↦ nxtlh↦r" as "nxtlh↦r".
    rewrite -own_loc_na_vec_cons.
    iCombine "nxtlh↦l nxtlh↦r" as "nxtlh↦".
    rewrite (_: nxtlh >> lvl = nxtlh >> (length (repeat #lt lvl))); [|by rewrite repeat_length].
    rewrite -own_loc_na_vec_app.

    rewrite (_: repeat #lt lvl ++ #lt :: repeat #(None &ₜ 0) (ML - lvl)
                = repeat #lt (lvl + 1) ++ repeat #null (ML + 1 - (lvl + 1))); last first.
    { rewrite (repeat_app #lt). simpl. simplify_list_eq.
      rewrite (_: ML + 1 - (lvl + 1) = ML - lvl); [|lia]. done. }
    rewrite (_: (Z.of_nat lvl + 1 = Z.of_nat (lvl + 1))%Z); [|lia].
    iApply ("IH" $! (lvl + 1) with "[] HΦ lh↦ lh₁↦ lh₂↦ lh₃↦ †lh †nxtlh HMlh HMlh₃ lt↦
      lt₁↦ lt₂↦ lt₃↦ nxtlt↦ †lt †nxtlt HMlt HMlt₃ nxtlh↦").
    iPureIntro. lia. }

  iClear "IH". have EQlvl : lvl = ML + 1 by lia. subst lvl. clear LTMLlvl LElvl.
  rewrite (_: ML + 1 - (ML + 1) = 0); [|lia]. simplify_list_eq.
  rewrite bool_decide_true; [|lia]. wp_pures.

  iAssert (⌜ lh ≠ lt ⌝)%I with "[-]" as %NEQlhlt.
  { iIntros (?). subst lt.
    iDestruct (own_loc_na_combine with "lh↦ lt↦") as "H".
    iDestruct (own_loc_na_frac_1 with "H") as %?. done. }

  iCombine "lh↦ lh₁↦ lh₂↦ lh₃↦ nxtlh↦ lt↦ lt₁↦ lt₂↦ lt₃↦ nxtlt↦" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0") as (V1) "(#⊒V1 & %LeV0V1 & (lh↦@V1 &
    lh₁↦@V1 & lh₂↦@V1 & lh₃↦@V1 & nxtlh↦@V1 & lt↦@V1 & lt₁↦@V1 & lt₂↦@V1 & lt₃↦@V1 & nxtlt↦@V1))".

  (* Allocate `append_only_loc`s for all shared pointers *)
  iAssert (|==> ∃ Glvlh γlh γwh,
    ⌜ (length Glvlh = ML + 1)%nat ∧ Glvlh.*1.*1 !! 0 = Some γlh
    ∧ Glvlh.*2 !! 0 = Some γwh ⌝ ∗ ⎡mono_list_auth_own γwh (1/2)%Qp [0]⎤ ∗
    ([∗ list] gen↦glvl ∈ Glvlh,
      ∃ eVl,
        OmoAuth glvl.1.1 glvl.1.2 (1/2)%Qp [eVl] (omo_append_w [] 0 []) [(0, (#lt, V1))] _ ∗
        @{V1} append_only_loc (nxtlh >> gen) glvl.1.1 ∅ cas_only ∗
        match gen with
        | 0 => ⎡mono_list_auth_own glvl.2 (1/2)%Qp [0]⎤
        | S _ => ⎡mono_list_auth_own glvl.2 1%Qp [0]⎤
        end) ∗
    [∗ list] gen↦glvl ∈ Glvlh,
      ∃ eVl,
        OmoEinfo glvl.1.1 0 eVl ∗ ⌜ eVl.(type) = WriteE (#lt, V1) ⌝ ∗
        @{V1} OmoEview glvl.1.1 {[0]})%I with "[nxtlh↦@V1]" as ">H".
  { iInduction ML as [|ML] "IH".
    - simpl. rewrite own_loc_na_vec_singleton.

      iAssert (|==> @{V1} (∃ γlh γlsh V1' eVl, ⊒V1' ∗
        OmoAuth γlh γlsh (1/2)%Qp [eVl] (omo_append_w [] 0 []) [(0, (#lt, V1'))] _ ∗ OmoEview γlh {[ 0 ]} ∗
        append_only_loc nxtlh γlh ∅ cas_only ∗ OmoEinfo γlh 0 eVl ∗ ⌜ eVl.(type) = WriteE (#lt, V1') ∧ V1 ⊑ V1' ⌝))%I
          with "[nxtlh↦@V1]" as ">H".
      { iAssert (@{V1} ⊒V1)%I with "[]" as "⊒V1@V1"; [done|].
        iCombine "nxtlh↦@V1 ⊒V1@V1" as "Res".
        rewrite -view_at_bupd. iApply (view_at_mono with "Res"); [done|].
        iIntros "[nxtlh↦ #⊒V1]".
        iMod (append_only_loc_cas_only_from_na_rel_cofinite ∅ with "⊒V1 nxtlh↦") as (γlh γlsh V1' eVl)
          "(_ & #⊒V1' & Mlh● & [#⊒Mlh@V1' #⊒V1@V1'] & omolh↦ & _ & #el✓eVl & [%eVlEV _])"; [done|].
        iModIntro. repeat iExists _.
        iDestruct (view_at_elim with "⊒V1' ⊒Mlh@V1'") as "⊒Mlh".
        iFrame "⊒V1' Mlh● ⊒Mlh omolh↦ el✓eVl".
        rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V1@V1'" as %?. done. }
      iDestruct "H" as (γlh γlsh V1' eVl0) "(#⊒V1'@V1 & Mlh● & #⊒Mlh@V1 & omolh↦ & #e0✓eVl0 & [%eVl0EV %LeV1V1'])".
      iAssert (⌜ V1' = V1 ⌝)%I with "[]" as %->.
      { iDestruct (view_at_unfold with "⊒V1'@V1") as "H". rewrite monPred_at_in. iDestruct "H" as %?. solve_lat. }
      rewrite !view_at_objective_iff.

      iMod (mono_list_own_alloc [0]) as (γwh) "[[Hγwh Hγwh'] _]".
      iModIntro. iExists [(γlh, γlsh, γwh)],γlh,γwh. iSplit; [done|]. iFrame "Hγwh'". iSplitL.
      + iApply big_sepL_singleton. repeat iExists _. rewrite shift_0 /=. iFrame "Mlh● omolh↦ Hγwh".
      + iApply big_sepL_singleton. repeat iExists _. iFrame "⊒Mlh@V1 e0✓eVl0". done.
    - rewrite (_: S ML + 1 = (ML + 1) + 1); [|lia].
      rewrite (repeat_app #lt (ML + 1) 1) /= own_loc_na_vec_app repeat_length own_loc_na_vec_singleton.
      iDestruct "nxtlh↦@V1" as "[nxtlh↦l@V1 nxtlh↦@V1]".

      iMod ("IH" with "nxtlh↦l@V1") as "H". iClear "IH".
      iDestruct "H" as (Glvlh γlh γwh) "((%LENGlvlh & %Hγlh & %Hγwh) & Hγwh● & BIG1 & #BIG2)".

      iAssert (|==> @{V1} (∃ γl γls V1' eVl, ⊒V1' ∗
        OmoAuth γl γls (1/2)%Qp [eVl] (omo_append_w [] 0 []) [(0, (#lt, V1'))] _ ∗ OmoEview γl {[ 0 ]} ∗
        append_only_loc (nxtlh >> (ML + 1)) γl ∅ cas_only ∗ OmoEinfo γl 0 eVl ∗ ⌜ eVl.(type) = WriteE (#lt, V1') ∧ V1 ⊑ V1' ⌝))%I
          with "[nxtlh↦@V1]" as ">H".
      { iAssert (@{V1} ⊒V1)%I with "[]" as "⊒V1@V1"; [done|].
        iCombine "nxtlh↦@V1 ⊒V1@V1" as "Res".
        rewrite -view_at_bupd. iApply (view_at_mono with "Res"); [done|].
        iIntros "[nxtlh↦ #⊒V1]".
        iMod (append_only_loc_cas_only_from_na_rel_cofinite ∅ with "⊒V1 nxtlh↦") as (γl γls V1' eVl)
          "(_ & #⊒V1' & Ml● & [#⊒Ml@V1' #⊒V1@V1'] & omol↦ & _ & #el✓eVl & [%eVlEV _])"; [done|].
        iModIntro. repeat iExists _.
        iDestruct (view_at_elim with "⊒V1' ⊒Ml@V1'") as "⊒Ml".
        iFrame "⊒V1' Ml● ⊒Ml omol↦ el✓eVl".
        rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V1@V1'" as %?. done. }
      iDestruct "H" as (γl γls V1' eVl0) "(#⊒V1'@V1 & Ml● & #⊒Ml@V1 & omol↦ & #e0✓eVl0 & [%eVl0EV %LeV1V1'])".
      iAssert (⌜ V1' = V1 ⌝)%I with "[]" as %->.
      { iDestruct (view_at_unfold with "⊒V1'@V1") as "H". rewrite monPred_at_in. iDestruct "H" as %?. solve_lat. }
      rewrite !view_at_objective_iff.

      iMod (mono_list_own_alloc [0]) as (γw) "[Hγw● _]".
      iModIntro. iExists (Glvlh ++ [(γl, γls, γw)]),γlh,γwh. iFrame "Hγwh●".
      iSplitR; last iSplitL.
      + iPureIntro. rewrite app_length !fmap_app /=.
        rewrite !lookup_app_l; [|rewrite !fmap_length;lia..].
        split_and!; try done. lia.
      + iApply big_sepL_snoc. iFrame "BIG1". iExists eVl0. simpl.
        rewrite LENGlvlh (_: ML + 1 = S ML); [|lia].
        iFrame "Ml● omol↦ Hγw●".
      + iApply big_sepL_snoc. iFrame "BIG2". iExists eVl0. simpl.
        iFrame "e0✓eVl0 ⊒Ml@V1". iPureIntro. done. }
  iDestruct "H" as (Glvlh γlh γwh) "((%EQlenGlvlh & %Hγlh & %Hγwh) & Hγwh● & BIGGlvlh1 & #BIGGlvlh2)".

  iAssert (|==> @{V1} (∃ γmₕ γmsₕ V1' eVmₕ, ⊒V1' ∗
    OmoAuth γmₕ γmsₕ (1/2)%Qp [eVmₕ] (omo_append_w [] 0 []) [(0, (#false, V1'))] _ ∗ OmoEview γmₕ {[ 0 ]} ∗
    append_only_loc (lh >> 3) γmₕ ∅ cas_only ∗ OmoEinfo γmₕ 0 eVmₕ ∗ ⌜ eVmₕ.(type) = WriteE (#false, V1') ∧ V1 ⊑ V1' ⌝))%I
    with "[lh₃↦@V1]" as ">H".
  { iAssert (@{V1} ⊒V1)%I with "[]" as "⊒V1@V1"; [done|].
    iCombine "lh₃↦@V1 ⊒V1@V1" as "RES".
    rewrite -view_at_bupd. iApply (view_at_mono with "RES"); [done|].
    iIntros "[pts #⊒V1]".
    iMod (append_only_loc_cas_only_from_na_rel_cofinite ∅ with "⊒V1 pts") as (γmₕ γmsₕ V1' eVmₕ)
      "(_ & #⊒V1' & Mm● & [#⊒Mm@V1' #⊒V1@V1'] & omom↦ & _ & #emₕ✓eVmₕ & [%eVmₕEV _])"; [done|].
    iModIntro. repeat iExists _.
    iDestruct (view_at_elim with "⊒V1' ⊒Mm@V1'") as "⊒Mm".
    iFrame "⊒V1' Mm● ⊒Mm omom↦ emₕ✓eVmₕ".
    rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V1@V1'" as %?. done. }
  iDestruct "H" as (????) "(#⊒V1'@V1 & Mmₕ● & #⊒Mmₕ@V1 & omomₕ↦ & #emₕ✓eVmₕ & [%eVmₕEV %LeV1V1'])".
  iAssert (⌜ V1' = V1 ⌝)%I with "[-]" as %->; [|iClear "⊒V1'@V1"; clear LeV1V1'].
  { iEval (rewrite view_at_unfold monPred_at_in) in "⊒V1'@V1".
    iDestruct "⊒V1'@V1" as %LeV1'V1. iPureIntro. solve_lat. }
  iEval (rewrite view_at_objective_iff) in "Mmₕ● emₕ✓eVmₕ".
  iMod (mono_list_own_alloc [0]) as (γmwₕ) "[Hγmwₕ● #Hγmwₕ◯]".
  iMod (meta_set _ _ (γmₕ, γmsₕ, γmwₕ) nroot with "HMlh₃") as "#HMlh₃"; [solve_lat|].

  iAssert (|==> ∃ Glvlt γlt γwt,
    ⌜ (length Glvlt = ML + 1)%nat ∧ Glvlt.*1.*1 !! 0 = Some γlt ∧ γlt ≠ γlh
    ∧ Glvlt.*2 !! 0 = Some γwt ⌝ ∗ ⎡mono_list_auth_own γwt (1/2)%Qp [0]⎤ ∗
    ([∗ list] gen↦glvl ∈ Glvlt,
      ∃ eVl,
        OmoAuth glvl.1.1 glvl.1.2 (1/2)%Qp [eVl] (omo_append_w [] 0 []) [(0, (#null, V1))] _ ∗
        @{V1} append_only_loc (nxtlt >> gen) glvl.1.1 ∅ cas_only ∗
        match gen with
        | 0 => ⎡mono_list_auth_own glvl.2 (1/2)%Qp [0]⎤
        | S _ => ⎡mono_list_auth_own glvl.2 1%Qp [0]⎤
        end) ∗
    [∗ list] gen↦glvl ∈ Glvlt,
      ∃ eVl,
        OmoEinfo glvl.1.1 0 eVl ∗ ⌜ eVl.(type) = WriteE (#null, V1) ⌝ ∗
        @{V1} OmoEview glvl.1.1 {[0]})%I with "[nxtlt↦@V1]" as ">H".
  { clear EQlenGlvlh. iInduction ML as [|ML] "IH".
    - simpl. rewrite own_loc_na_vec_singleton.

      iAssert (|==> @{V1} (∃ γlt γlst V1' eVl, ⌜ γlt ≠ γlh ⌝ ∗ ⊒V1' ∗
        OmoAuth γlt γlst (1/2)%Qp [eVl] (omo_append_w [] 0 []) [(0, (#null, V1'))] _ ∗ OmoEview γlt {[ 0 ]} ∗
        append_only_loc nxtlt γlt ∅ cas_only ∗ OmoEinfo γlt 0 eVl ∗ ⌜ eVl.(type) = WriteE (#null, V1') ∧ V1 ⊑ V1' ⌝))%I
          with "[nxtlt↦@V1]" as ">H".
      { iAssert (@{V1} ⊒V1)%I with "[]" as "⊒V1@V1"; [done|].
        iCombine "nxtlt↦@V1 ⊒V1@V1" as "Res".
        rewrite -view_at_bupd. iApply (view_at_mono with "Res"); [done|].
        iIntros "[nxtlt↦ #⊒V1]".
        iMod (append_only_loc_cas_only_from_na_rel_cofinite {[γlh]} with "⊒V1 nxtlt↦") as (γlt γlst V1' eVl)
          "(%NIN & #⊒V1' & Mlt● & [#⊒Mlt@V1' #⊒V1@V1'] & omolt↦ & _ & #el✓eVl & [%eVlEV _])"; [done|].
        iModIntro. repeat iExists _.
        iDestruct (view_at_elim with "⊒V1' ⊒Mlt@V1'") as "⊒Mlt".
        iFrame "⊒V1' Mlt● ⊒Mlt omolt↦ el✓eVl". iSplit. { iPureIntro. set_solver. }
        rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V1@V1'" as %?. done. }
      iDestruct "H" as (γlt γlst V1' eVl0) "(%NEQγltγlh & #⊒V1'@V1 & Mlt● & #⊒Mlt@V1 & omolt↦ & #e0✓eVl0 & [%eVl0EV %LeV1V1'])".
      iAssert (⌜ V1' = V1 ⌝)%I with "[]" as %->.
      { iDestruct (view_at_unfold with "⊒V1'@V1") as "H". rewrite monPred_at_in. iDestruct "H" as %?. solve_lat. }
      rewrite !view_at_objective_iff.

      iMod (mono_list_own_alloc [0]) as (γwt) "[[Hγwt Hγwt'] _]".
      iModIntro. iExists [(γlt, γlst, γwt)],γlt,γwt. iSplit; [done|]. iFrame "Hγwt'". iSplitL.
      + iApply big_sepL_singleton. repeat iExists _. rewrite shift_0 /=. iFrame "Mlt● omolt↦ Hγwt".
      + iApply big_sepL_singleton. repeat iExists _. iFrame "⊒Mlt@V1 e0✓eVl0". done.
    - rewrite (_: S ML + 1 = (ML + 1) + 1); [|lia].
      rewrite (repeat_app #null (ML + 1) 1) /= own_loc_na_vec_app repeat_length own_loc_na_vec_singleton.
      iDestruct "nxtlt↦@V1" as "[nxtlt↦l@V1 nxtlt↦@V1]".

      iMod ("IH" with "nxtlt↦l@V1") as "H". iClear "IH".
      iDestruct "H" as (Glvlt γlt γwt) "((%LENGlvlt & %Hγlt & %NEQγltγlh & %Hγwt) & Hγwt● & BIG1 & #BIG2)".

      iAssert (|==> @{V1} (∃ γl γls V1' eVl, ⊒V1' ∗
        OmoAuth γl γls (1/2)%Qp [eVl] (omo_append_w [] 0 []) [(0, (#null, V1'))] _ ∗ OmoEview γl {[ 0 ]} ∗
        append_only_loc (nxtlt >> (ML + 1)) γl ∅ cas_only ∗ OmoEinfo γl 0 eVl ∗ ⌜ eVl.(type) = WriteE (#null, V1') ∧ V1 ⊑ V1' ⌝))%I
          with "[nxtlt↦@V1]" as ">H".
      { iAssert (@{V1} ⊒V1)%I with "[]" as "⊒V1@V1"; [done|].
        iCombine "nxtlt↦@V1 ⊒V1@V1" as "Res".
        rewrite -view_at_bupd. iApply (view_at_mono with "Res"); [done|].
        iIntros "[nxtlt↦ #⊒V1]".
        iMod (append_only_loc_cas_only_from_na_rel_cofinite ∅ with "⊒V1 nxtlt↦") as (γl γls V1' eVl)
          "(_ & #⊒V1' & Ml● & [#⊒Ml@V1' #⊒V1@V1'] & omol↦ & _ & #el✓eVl & [%eVlEV _])"; [done|].
        iModIntro. repeat iExists _.
        iDestruct (view_at_elim with "⊒V1' ⊒Ml@V1'") as "⊒Ml".
        iFrame "⊒V1' Ml● ⊒Ml omol↦ el✓eVl".
        rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V1@V1'" as %?. done. }
      iDestruct "H" as (γl γls V1' eVl0) "(#⊒V1'@V1 & Ml● & #⊒Ml@V1 & omol↦ & #e0✓eVl0 & [%eVl0EV %LeV1V1'])".
      iAssert (⌜ V1' = V1 ⌝)%I with "[]" as %->.
      { iDestruct (view_at_unfold with "⊒V1'@V1") as "H". rewrite monPred_at_in. iDestruct "H" as %?. solve_lat. }
      rewrite !view_at_objective_iff.

      iMod (mono_list_own_alloc [0]) as (γw) "[Hγw● _]".
      iModIntro. iExists (Glvlt ++ [(γl, γls, γw)]),γlt,γwt. iFrame "Hγwt●".
      iSplitR; last iSplitL.
      + iPureIntro. rewrite app_length !fmap_app /=.
        rewrite !lookup_app_l; [|rewrite !fmap_length;lia..].
        split_and!; try done. lia.
      + iApply big_sepL_snoc. iFrame "BIG1". iExists eVl0. simpl.
        rewrite LENGlvlt (_: ML + 1 = S ML); [|lia].
        iFrame "Ml● omol↦ Hγw●".
      + iApply big_sepL_snoc. iFrame "BIG2". iExists eVl0. simpl.
        iFrame "e0✓eVl0 ⊒Ml@V1". iPureIntro. done. }
  iDestruct "H" as (Glvlt γlt γwt) "((%EQlenGlvlt & %Hγlt & %NEQγltγlh & %Hγwt) & Hγwt● & BIGGlvlt1 & #BIGGlvlt2)".

  iAssert (|==> @{V1} (∃ γmₜ γmsₜ V1' eVmₜ, ⊒V1' ∗
    OmoAuth γmₜ γmsₜ (1/2)%Qp [eVmₜ] (omo_append_w [] 0 []) [(0, (#false, V1'))] _ ∗ OmoEview γmₜ {[ 0 ]} ∗
    append_only_loc (lt >> 3) γmₜ ∅ cas_only ∗ OmoEinfo γmₜ 0 eVmₜ ∗ ⌜ eVmₜ.(type) = WriteE (#false, V1') ∧ V1 ⊑ V1' ⌝))%I
    with "[lt₃↦@V1]" as ">H".
  { iAssert (@{V1} ⊒V1)%I with "[]" as "⊒V1@V1"; [done|].
    iCombine "lt₃↦@V1 ⊒V1@V1" as "RES".
    rewrite -view_at_bupd. iApply (view_at_mono with "RES"); [done|].
    iIntros "[pts #⊒V1]".
    iMod (append_only_loc_cas_only_from_na_rel_cofinite ∅ with "⊒V1 pts") as (γmₜ γmsₜ V1' eVmₜ)
      "(_ & #⊒V1' & Mm● & [#⊒Mm@V1' #⊒V1@V1'] & omom↦ & _ & #emₜ✓eVmₜ & [%eVmₜEV _])"; [done|].
    iModIntro. repeat iExists _.
    iDestruct (view_at_elim with "⊒V1' ⊒Mm@V1'") as "⊒Mm".
    iFrame "⊒V1' Mm● ⊒Mm omom↦ emₜ✓eVmₜ".
    rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V1@V1'" as %?. done. }
  iDestruct "H" as (????) "(#⊒V1'@V1 & Mmₜ● & #⊒Mmₜ@V1 & omomₜ↦ & #emₜ✓eVmₜ & [%eVmₜEV %LeV1V1'])".
  iAssert (⌜ V1' = V1 ⌝)%I with "[-]" as %->; [|iClear "⊒V1'@V1"; clear LeV1V1'].
  { iEval (rewrite view_at_unfold monPred_at_in) in "⊒V1'@V1".
    iDestruct "⊒V1'@V1" as %LeV1'V1. iPureIntro. solve_lat. }
  iEval (rewrite view_at_objective_iff) in "Mmₜ● emₜ✓eVmₜ".
  iMod (mono_list_own_alloc [0]) as (γmwₜ) "[Hγmwₜ● #Hγmwₜ◯]".
  iMod (meta_set _ _ (γmₜ, γmsₜ, γmwₜ) nroot with "HMlt₃") as "#HMlt₃"; [solve_lat|].

  have [[[γlh' γlsh] γwh'] H0Glvlh] : is_Some (Glvlh !! 0) by destruct Glvlh.
  have [[[γlt' γlst] γwt'] H0Glvlt] : is_Some (Glvlt !! 0) by destruct Glvlt.
  rewrite !list_lookup_fmap !H0Glvlh in Hγlh,Hγwh.
  rewrite !list_lookup_fmap !H0Glvlt in Hγlt,Hγwt.
  inversion Hγlh. inversion Hγwh. inversion Hγlt. inversion Hγwt.
  subst γlh' γwh' γlt' γwt'. clear Hγlh Hγwh Hγlt Hγwt.

  iDestruct (big_sepL_lookup with "BIGGlvlh2") as "H"; [done|].
  iDestruct "H" as (eVlh) "(elh✓eVlh & %eVlhEV & ⊒Mlh0)".
  iDestruct (big_sepL_lookup with "BIGGlvlt2") as "H"; [done|].
  iDestruct "H" as (?) "(_ & _ & ⊒Mlt0)". clear eVl.

  (* Allocate resource for reachability analysis *)
  iDestruct (big_sepL_lookup_acc with "BIGGlvlh1") as "[H BIGGlvlh1]"; [done|].
  iDestruct "H" as (?) "(Mlh● & omolh↦ & H)".
  iMod (ReachableInv_alloc lh γlh) as (γr) "(Hγr & #Iγh & #Tlhinner & #OPlh)".
  iDestruct ("BIGGlvlh1" with "[Mlh● omolh↦ H]") as "BIGGlvlh1". { iExists _. iFrame. } clear eVl.
  iDestruct (big_sepL_lookup_acc with "BIGGlvlt1") as "[H BIGGlvlt1]"; [done|].
  iDestruct "H" as (?) "(Mlt● & omolt↦ & H)".
  iMod (new_link_to_new_node γlt with "Hγr [] OPlh elh✓eVlh []") as "(Hγr & #Tltinner & #OPlt & PBlt & #elh↦ₗγlt)".
  { iPureIntro. set_solver. } { rewrite eVlhEV. done. } simpl.
  iDestruct ("BIGGlvlt1" with "[Mlt● omolt↦ H]") as "BIGGlvlt1". { iExists _. iFrame. } clear eVl.
  iClear "elh✓eVlh". clear eVlhEV eVlh.

  (* Allocate some ghost resources *)
  iMod (@ghost_map_alloc_empty _ loc gname) as (γgn) "Hγgn".
  iMod (@ghost_map_alloc_empty _ loc nat) as (γp) "Hγp".

  iMod (ghost_map_insert lh 0 with "Hγp") as "[Hγp lh↪γp]"; [done|].
  iMod (ghost_map_insert lt 0 with "Hγp") as "[Hγp lt↪γp]"; [by rewrite lookup_insert_ne|].
  iMod (ghost_map_insert_persist lh γlh with "Hγgn") as "[Hγgn #lh↪γlh]"; [done|].
  iMod (ghost_map_insert_persist lt γlt with "Hγgn") as "[Hγgn #lt↪γlt]"; [by rewrite lookup_insert_ne|].

  (* Some add-hoc assertions... *)
  iAssert (NodeTracked' γr γgn γlh lh)%I with "[]" as "Tlh"; [iFrame "#"|].
  iAssert (NodeTracked' γr γgn γlt lt)%I with "[]" as "Tlt"; [iFrame "#"|].
  iAssert (@{V1} OmoSeenEventS γr γgn γlh 0)%I with "[]" as "⊒elh0@V1".
  { iDestruct (big_sepL_lookup with "BIGGlvlh2") as "H"; [done|].
    iDestruct "H" as (eVlh) "(elh✓eVlh & %eVlhEV & ⊒elh@V1)".
    simpl. iSplit.
    - iExists 0. iFrame "⊒elh@V1". iApply view_at_objective_iff.
      iApply (OmoEq_get_from_Einfo with "elh✓eVlh").
    - repeat iExists _. iFrame "elh✓eVlh". rewrite eVlhEV. iSplit; [done|]. done. }

  (* Allocate per-key OmoAuth *)
  set eVop := mkOmoEvent Init V1 {[0]}.
  set Ek := [eVop].
  set omok := omo_append_w [] 0 [].
  set stlistk : list per_key_state := [(false, V1)].
  set links := [Link γlh 0].

  iAssert (|==> ∃ OL, ⌜ OL.*1.*1 = Zseq lb (ub - 1) ⌝ ∗
    [∗ list] gen↦x ∈ OL,
      let GL : list (gname * per_key_state) := [(x.2.2, (false, V1))] in
      (⌜ x.1.1 = (lb + gen)%Z  ⌝ ∗ @{V1} OmoEview x.1.2.1 {[0]} ∗
      OmoHbSingletonS γr γgn x.1.2.1 γlh 0 0 ∗
      OmoHbSingleton x.1.2.1 γmₕ 0 0 ∗
      OmoHbSingleton x.1.2.1 γmₜ 0 0 ∗
      OmoGname x.1.2.1 x.2.1 ∗
      ⎡mono_list_lb_own x.2.1 GL⎤ ∗ ⎡mono_list_lb_own x.2.2 links⎤ ∗
      (∃ omo, OmoSnapOmo x.1.2.1 x.1.2.2 omo ∗ ⌜ OmoUBgen omo {[0]} 0 ⌝)) ∗
      OmoAuth x.1.2.1 x.1.2.2 (1/2)%Qp Ek omok stlistk _ ∗
      OmoAuth x.1.2.1 x.1.2.2 (1/2)%Qp Ek omok stlistk _ ∗
      OmoTokenW x.1.2.1 0 ∗
      ⎡mono_list_auth_own x.2.1 (1/2)%Qp GL⎤ ∗ ⎡mono_list_auth_own x.2.1 (1/2)%Qp GL⎤ ∗
      ⎡mono_list_auth_own x.2.2 (1/2)%Qp links⎤ ∗ ⎡mono_list_auth_own x.2.2 (1/2)%Qp links⎤
      )%I with "[]" as ">(%OL & %EQOL & BIGOL)".
  { set diff := Z.to_nat (ub - lb).
    have EQub : (ub = lb + Z.of_nat diff)%Z by lia. rewrite EQub. clear EQub LTlbub.
    move: diff => diff. iInduction diff as [|diff] "IH".
    - iModIntro. iExists []. iSplit; [|by iApply big_sepL_nil]. iPureIntro.
      rewrite (_: (lb + 0%nat - 1 = lb - 1)%Z); [|lia].
      rewrite /Zseq (_: Z.to_nat (lb - 1 - lb + 1) = 0); [|lia]. simpl. done.
    - iMod "IH" as (OL) "[%EQOL BIGOL]".
      iMod (mono_list_own_alloc links) as (γgl) "[[Hγgl Hγgl'] #Hγgl◯]".
      set GL : list (gname * per_key_state) := [(γgl, (false, V1))].
      iMod (mono_list_own_alloc GL) as (γkg) "[[Hγkg Hγkg'] #Hγkg◯]".

      iMod (OmoAuth_alloc_Gname_no_Token eVop (false, V1) γkg)
        as (γk γks) "(M● & #⊒M@V1 & #e✓eV & _ & #GNγk & WCOMMIT)";
          [by apply per_key_step_Init|done|].
      iMod (OmoHbSingletonS_new with "M● e✓eV ⊒elh0@V1") as "[M● #e⊒elh0]"; [done|].

      iAssert (@{V1} OmoSeenEvent γmₕ 0)%I with "[]" as "⊒emₕ@V1".
      { iExists 0. iFrame "⊒Mmₕ@V1". iApply view_at_objective_iff.
        iApply (OmoEq_get_from_Einfo with "emₕ✓eVmₕ"). }

      iAssert (@{V1} OmoSeenEvent γmₜ 0)%I with "[]" as "⊒emₜ@V1".
      { iExists 0. iFrame "⊒Mmₜ@V1". iApply view_at_objective_iff.
        iApply (OmoEq_get_from_Einfo with "emₜ✓eVmₜ"). }

      iMod (OmoHbSingleton_new with "M● e✓eV ⊒emₕ@V1") as "[M● #e⊒emₕ]"; [done|].
      iMod (OmoHbSingleton_new with "M● e✓eV ⊒emₜ@V1") as "[M● #e⊒emₜ]"; [done|].
      iDestruct (OmoHbToken_finish with "M●") as "[M● M●']".
      iDestruct (OmoSnapOmo_get with "M●") as "#M◯".

      iModIntro. iExists (OL ++ [(((lb + length OL)%Z, (γk, γks)), (γkg, γgl))]). iSplit.
      + iPureIntro. destruct diff.
        * rewrite /Zseq (_: Z.to_nat (lb + 0%nat - 1 - lb + 1) = 0) in EQOL; [|lia]. simpl in EQOL.
          destruct OL; [|done].
          rewrite /Zseq (_: Z.to_nat (lb + 1%nat - 1 - lb + 1) = 1); [|lia]. simpl.
          rewrite (_: (lb + 0%nat)%Z = (0%nat + lb)%Z); [|lia]. done.
        * rewrite (Zseq_split _ (lb + diff)); try lia. rewrite !fmap_app EQOL /=.
          rewrite (_: (lb + S diff - 1 = lb + diff)%Z); [|lia].
          rewrite {3}/Zseq (_: Z.to_nat (lb + S (S diff) - 1 - (lb + diff + 1) + 1) = 1); [|lia].
          apply (f_equal length) in EQOL as EQLen.
          rewrite /Zseq !fmap_length seq_length (_: Z.to_nat (lb + S diff - 1 - lb + 1) = diff + 1) in EQLen; [|lia].
          rewrite /= (_: (0%nat + (lb + diff + 1))%Z = (lb + length OL)%Z); [|lia]. done.
      + iApply big_sepL_snoc. iFrame "BIGOL". simpl.
        iFrame "M● M●' WCOMMIT ⊒M@V1 GNγk Hγkg Hγkg' Hγkg◯ Hγgl Hγgl' Hγgl◯ e⊒elh0 e⊒emₕ e⊒emₜ".
        iSplit. { done. }
        iExists _. iFrame "M◯". iPureIntro. unfold OmoUBgen. intros.
        have EQe : e = 0 by set_solver. subst e.
        exists (wr_event 0). simpl. done. }

  iDestruct (big_sepL_sep with "BIGOL") as "[#BIG1 BIG2]".
  iDestruct (big_sepL_sep with "BIG2") as "[BIG2 BIG3]".
  iDestruct (big_sepL_sep with "BIG3") as "[BIG3 BIG4]".
  iDestruct (big_sepL_sep with "BIG4") as "[BIG4 BIG5]".
  iDestruct (big_sepL_sep with "BIG5") as "[BIG5 BIG6]".
  iDestruct (big_sepL_sep with "BIG6") as "[BIG6 BIG7]".
  iDestruct (big_sepL_sep with "BIG7") as "[BIG7 BIG8]".
  set kN := @list_to_map Z _ (gmap Z _) _ _ OL.*1.

  (* Allocate more ghost resources *)
  iMod (@ghost_map_alloc_empty _ Z (gname * gname)) as (γkn) "Hγkn".
  iMod (meta_set _ _ (0, lb, V1, Glvlh, nxtlh) nroot with "HMlh") as "#HMlh"; [solve_ndisj|].
  iMod (meta_set _ _ (0, ub, V1, Glvlt, nxtlt) nroot with "HMlt") as "#HMlt"; [solve_ndisj|].
  iMod (own_alloc (to_agree (γkn, γr, γp, γgn, lb, ub, ML))) as (γg) "#Hγg"; [done|].

  (* Initialize invariant *)
  iAssert (|==> ⎡ghost_map_auth γkn 1 kN⎤ ∗
    [∗ list] x ∈ OL, ⎡x.1.1 ↪[γkn]□ (x.1.2.1, x.1.2.2)⎤)%I with "[Hγkn]" as ">[Hγkn #BIG9]".
  { iClear "#".
    have [diff EQub] : ∃ (diff : nat), (ub = lb + Z.of_nat diff)%Z.
    { exists (Z.to_nat (ub - lb)). lia. }
    rewrite EQub in EQOL. clear EQub LTlbub.
    subst kN.
    iInduction diff as [|diff] "IH" forall (OL EQOL).
    { rewrite /Zseq in EQOL.
      rewrite (_: Z.to_nat (lb + Z.of_nat 0 - 1 - lb + 1)%Z = 0) in EQOL; [|lia].
      simpl in EQOL. destruct OL; [|done].
      simpl. iModIntro. iFrame "Hγkn". }

    destruct (decide (diff = 0)) as [->|NEQdiff].
    { rewrite /Zseq (_: Z.to_nat (lb + Z.of_nat 1 - 1 - lb + 1) = 1) in EQOL; [|lia].
      rewrite /= (_: Z.of_nat 0 + lb = lb)%Z in EQOL; [|lia].
      destruct OL as [|x OL]; [done|]. destruct OL; [|done].
      destruct x as [[?[??]][??]]. simpl in *. inversion EQOL. subst z. clear EQOL.

      iMod (ghost_map_insert_persist lb (g, g0) with "Hγkn") as "[Hγkn #ELEM]"; [done|].
      iModIntro. simpl. iFrame "Hγkn ELEM". }

    rewrite (Zseq_split lb (lb + diff - 1)%Z (lb + S diff - 1)%Z) in EQOL; [|lia|lia].
    rewrite (_: Zseq (lb + diff - 1 + 1) (lb + S diff - 1) = [lb + diff])%Z in EQOL; last first.
    { rewrite /Zseq (_: Z.to_nat (lb + Z.of_nat (S diff) - 1 - (lb + Z.of_nat diff - 1 + 1) + 1) = 1); [|lia].
      simpl. rewrite (_: Z.of_nat 0 + (lb + Z.of_nat diff - 1 + 1) = lb + Z.of_nat diff)%Z; [|lia]. done. }

    destruct OL as [|x OL] using rev_ind.
    { exfalso. apply (f_equal length) in EQOL.
      rewrite !fmap_length app_length /= in EQOL. lia. }
    clear IHOL. rewrite fmap_app in EQOL.

    rewrite fmap_app in EQOL.
    apply app_inj_2 in EQOL; [|by rewrite fmap_length /=].
    destruct EQOL as [EQOL EQ]. destruct x as [[?[??]][??]]. simpl in *.
    inversion EQ. subst z. clear EQ.

    iMod ("IH" $! OL with "[] Hγkn") as "[Hγkn BIG]"; [iPureIntro; done|].

    iMod (ghost_map_insert_persist (lb + diff)%Z (g, g0) with "Hγkn")
      as "[Hγkn #ELEM]".
    { apply not_elem_of_list_to_map. unfold not. intros H.
      rewrite elem_of_list_lookup in H. destruct H as [i Hi].
      rewrite !list_lookup_fmap in Hi.

      destruct (OL !! i) eqn:OLi; [|done].
      apply (f_equal ((!!) i)) in EQOL as OLi'.
      do 2 rewrite list_lookup_fmap in OLi'.
      rewrite OLi in OLi'.

      simpl in Hi. simpl in OLi'.
      rewrite OLi' in Hi.
      apply lookup_Zseq_Some in Hi as COND. lia. }

    iModIntro. rewrite fmap_app /= list_to_map_snoc; last first.
    { unfold not. intros H.
      rewrite elem_of_list_lookup in H. destruct H as [i Hi].
      rewrite !list_lookup_fmap in Hi.

      destruct (OL !! i) eqn:OLi; [|done].
      apply (f_equal ((!!) i)) in EQOL as OLi'.
      do 2 rewrite list_lookup_fmap in OLi'.
      rewrite OLi in OLi'.

      simpl in Hi. simpl in OLi'.
      rewrite OLi' in Hi.
      apply lookup_Zseq_Some in Hi as COND. lia. }

    iFrame "Hγkn". iApply big_sepL_snoc. iFrame "BIG ELEM". }

  iAssert (⌜ NoDup OL.*1.*1 ⌝)%I with "[]" as %NODUP.
  { clear EQOL. iClear "BIG9".
    have [i Hi] : ∃ i, OL.*1.*1 = drop (length OL - i) OL.*1.*1.
    { exists (length OL). rewrite (_: length OL - length OL = 0); [|lia].
      rewrite drop_0. done. }
    rewrite Hi. clear Hi.
    iInduction i as [|i] "IH".
    - iPureIntro. rewrite Nat.sub_0_r drop_ge; [constructor|]. rewrite !fmap_length. lia.
    - iDestruct "IH" as %H. destruct (le_lt_dec (length OL) i) as [LE|LT].
      + iPureIntro. rewrite (_: length OL - i = 0) in H; [|lia].
        rewrite (_: length OL - S i = 0); [|lia]. done.
      + have [x Hx] : is_Some (OL !! (length OL - S i)) by rewrite lookup_lt_is_Some; lia.
        erewrite drop_S; [|by rewrite !list_lookup_fmap Hx].
        rewrite (_: S (length OL - S i) = length OL - i); [|lia].

        iAssert (⌜ x.1.1 ∉ drop (length OL - i) OL.*1.*1 ⌝)%I with "[]" as %NIN.
        { iIntros (IN).
          rewrite elem_of_list_lookup in IN. destruct IN as [j Hj].
          rewrite lookup_drop in Hj.
          rewrite list_lookup_fmap_Some in Hj. des.
          rewrite list_lookup_fmap_Some in Hj. des.
          iDestruct (big_sepL_lookup with "BIG1") as "H"; [exact Hj|].
          iDestruct "H" as "[%EQ _]". rewrite -Hj1 -Hj0 in EQ.

          iDestruct (big_sepL_lookup with "BIG1") as "H"; [exact Hx|].
          iDestruct "H" as "[%EQ' _]". lia. }

        iPureIntro. constructor; try done. }

  iAssert (PerKeyOmoInv γkn γr γgn kN lb)%I with "[BIG2 BIG5 BIG7]" as "HkN".
  { rewrite /PerKeyOmoInv big_opM_map_to_list map_to_list_to_map; [|done].
    iCombine "BIG1 BIG2" as "BIG". rewrite -big_sepL_sep.
    iCombine "BIG BIG5" as "BIG". rewrite -big_sepL_sep.
    iCombine "BIG BIG7" as "BIG". rewrite -big_sepL_sep.
    iCombine "BIG BIG9" as "BIG". rewrite -big_sepL_sep.
    iApply big_sepL_fmap. iApply (big_sepL_impl with "BIG"). iModIntro. iIntros (???) "H".
    iDestruct "H" as "[[[[(%Pures & #⊒M & #HB & #HBₕ & #HBₜ & #GN & #GL◯ & #links◯ & #UB) Mk●] GL●] links●] #ELEM]".

    iExists x.1.2.1,x.1.2.2,Ek,omok,x.2.1,[(x.2.2,(false,V1))].
    iFrame "GN ELEM GL● Mk●". iSplit; last iSplitL.
    - iPureIntro. destruct x as [[?[??]][??]]. simpl in *. subst z. done.
    - iApply big_sepL_singleton. repeat iExists _. iSplitR; [done|]. simpl.
      iExists _. iFrame "links●".
      iApply big_sepL_singleton. iSplitL.
      + repeat iExists _. iFrame "GL◯ links◯". rewrite !take_0 /=.
        iPureIntro. split_and!; try done.
      + repeat iExists _. iFrame "Tlh". iSplitR.
        { repeat iExists _. iFrame "HMlh". }

        destruct (decide (lb = x.1.1)); [|done].
        iIntros (j) "%LTj". lia.
    - iIntros (e eidx Heidx).
      destruct eidx. { rewrite lookup_omo_ro_event omo_append_w_read_op /= in Heidx. by destruct gen. }
      rewrite lookup_omo_wr_event in Heidx. destruct gen; try done. inversion Heidx. subst e. clear Heidx.
      iDestruct (big_sepL_lookup with "BIGGlvlh2") as "H"; [done|].
      iDestruct "H" as (eVlh) "(elh✓eVlh & %eVlhEV & _)".
      iExists _,_,(Link γlh 0),0,_. iFrame "OPlh".
      iDestruct (mono_list_idx_own_get with "GL◯") as "$"; [done|].
      iDestruct (mono_list_idx_own_get with "links◯") as "$"; [done|].
      iSplit; last iSplit.
      + repeat iExists _. iFrame "Tlh elh✓eVlh". rewrite eVlhEV. iSplit; last iSplit.
        * repeat iExists _. iFrame "HMlh".
        * repeat iExists _. iFrame "HMlt".
        * iPureIntro. split; [done|].
          apply (f_equal length) in EQOL as LENOL.
          rewrite /Zseq !fmap_length seq_length in LENOL.
          apply lookup_lt_Some in H as LTk. lia.
      + repeat iExists _. iFrame "Tlh". iSplitR.
        { repeat iExists _. iFrame "HMlh". }
        iEval (rewrite decide_False; [|lia]). done.
      + iApply big_sepL_singleton. iFrame "HB".
        repeat iExists _. iFrame "elh✓eVlh Tlh". rewrite eVlhEV. iSplit; [done|].
        iSplit; last iSplit.
        * repeat iExists _. iFrame "HMlh".
        * repeat iExists _. iFrame "HMlt".
        * iApply big_sepL_forall. iIntros (i y Hy).
          have [z Hz] : is_Some (OL !! i).
          { apply (f_equal ((!!) i)) in EQOL.
            rewrite Hy in EQOL. apply lookup_lt_Some in EQOL.
            rewrite lookup_lt_is_Some. rewrite !fmap_length in EQOL. lia. }
          apply (f_equal ((!!) i)) in EQOL as Hy'.
          rewrite Hy !list_lookup_fmap Hz in Hy'. inversion Hy'. subst y. clear Hy'.

          iDestruct (big_sepL_lookup with "BIG1") as "H"; [exact Hz|].
          iDestruct "H" as "(%EQz11 & EVIEWz & HBz & _ & _ & GNz & GLz & linksz & _)".
          iDestruct (big_sepL_lookup with "BIG9") as "ELEMz"; [exact Hz|].
          iExists _,_,_,0,0. iFrame "ELEMz GNz".
          repeat iExists _. iFrame "GLz linksz". rewrite !take_0 /=. iPureIntro. done. }

  iAssert (@{V1} EdgeSetInv γr γgn (Link γlh 0) (EdgeSetInvSeen γkn γr γgn (Link γlh 0)))%I with "[]" as "#EInv⊒elh0@V1".
  { iDestruct (big_sepL_lookup with "BIGGlvlh2") as "H"; [done|].
    iDestruct "H" as (eVlh) "(elh✓eVlh & %eVlhEV & _)".
    repeat iExists _. iFrame "elh✓eVlh Tlh". rewrite eVlhEV. iSplit; [done|].
    iSplit. { repeat iExists _. iFrame "HMlh". done. }
    iSplit. { repeat iExists _. iFrame "HMlt". done. }

    iCombine "BIG1 BIG9" as "BIG".
    iDestruct (view_at_objective_iff _ V1 with "BIG") as "Res".
    iApply (view_at_mono with "Res"); [done|].
    iIntros "[#BIG1 #BIG9]".
    iApply big_sepL_forall. iIntros (i x Hx).

    have [y Hy] : is_Some (OL !! i).
    { rewrite lookup_lt_is_Some.
      apply lookup_lt_Some in Hx as LTi.
      apply (f_equal length) in EQOL. do 2 rewrite fmap_length in EQOL. lia. }
    apply (f_equal ((!!) i)) in EQOL as Hx'.
    rewrite Hx !list_lookup_fmap Hy in Hx'. inversion Hx'. subst x. clear Hx'.

    iDestruct (big_sepL_lookup with "BIG1") as "H"; [done|].
    iDestruct "H" as "(%EQy11 & SEEN & HB & _ & _ & GN & GL◯ & links◯ & _)".
    iDestruct (big_sepL_lookup with "BIG9") as "ELEM"; [done|].

    iExists _,_,_,0,0. iFrame "ELEM GN".
    repeat iExists _. iFrame "GL◯ links◯". rewrite !take_0 /=.
    iPureIntro. done. }

  iAssert (NodesInv γkn γr γp γgn {[γlt; γlh]} lb ub lh ML)%I
    with "[BIGGlvlh1 BIGGlvlt1 Mmₕ● omomₕ↦ Hγmwₕ● Mmₜ● omomₜ↦ Hγmwₜ● lh↦@V1 lh₁↦@V1 lh₂↦@V1
      lt↦@V1 lt₁↦@V1 lt₂↦@V1 lh↪γp lt↪γp]" as "Hnodes".
  { iApply big_sepS_insert; [set_solver|]. iSplitL "BIGGlvlt1 Mmₜ● omomₜ↦ Hγmwₜ● lt↦@V1 lt₁↦@V1 lt₂↦@V1 lt↪γp".
    - repeat iExists _. iFrame "Tlt HMlt".
      iSplitR; last iSplitR "Mmₜ● omomₜ↦ Hγmwₜ● BIGGlvlt1 lt↪γp"; last iSplitL "Mmₜ● omomₜ↦ Hγmwₜ●".
      + iPureIntro. rewrite !list_lookup_fmap H0Glvlt EQlenGlvlt. split_and!; try done.
        rewrite decide_True; [|lia]; try done.
        * lia.
        * have NEQ : ub ≠ lb by lia. done.
      + iSplitR; last iSplitR; last iSplitR.
        * iExists _. iFrame "OPlt". simpl. iFrame "⊒elh0@V1 EInv⊒elh0@V1".
        * repeat iExists _. iFrame "HMlt₃ ⊒Mmₜ@V1".
        * iDestruct (view_at_objective_iff _ V1 with "BIGGlvlt2") as "Res".
          iAssert (@{V1} ⊒V1)%I with "[]" as "⊒V1@V1"; [done|].
          iCombine "Res ⊒V1@V1" as "Res'".
          iApply (view_at_mono with "Res'"); [done|].
          iIntros "[#BIG #⊒V1]".
          iApply (big_sepL_impl with "BIG"). iModIntro.
          iIntros (???) "H". iDestruct "H" as (?) "(_ & _ & Seen)".
          iDestruct (view_at_elim with "⊒V1 Seen") as "Seen'". done.
        * iExists 1%Qp. rewrite EQlenGlvlt Nat.add_sub. iFrame.
      + repeat iExists _. iFrame "HMlt₃ Mmₜ● omomₜ↦ Hγmwₜ●". iSplitR; [iPureIntro; simpl; lia|]. iSplitL; [|done].
        repeat iExists _. iFrame "emₜ✓eVmₜ". iEval (rewrite decide_False; [|lia]). iPureIntro.
        rewrite eVmₜEV. done.
      + iAssert ([∗ list] k↦_ ∈ Glvlt, match k with | 0 => ⎡lt ↪[γp] 0⎤ | S _ => emp end)%I with "[lt↪γp]" as "BIG".
        { destruct Glvlt; [done|]. simpl. iFrame. done. }
        iCombine "BIGGlvlt1 BIG" as "BIG". rewrite -big_sepL_sep.

        iApply (big_sepL_impl with "BIG"). iModIntro. iIntros (i glvl Hglvl) "H".
        iDestruct "H" as "[(%eVl & Ml● & omol↦ & Hi) Hi']".
        iDestruct (OmoEinfo_get _ _ _ _ _ _ 0 with "Ml●") as "#el✓eVl"; [done|].
        iDestruct (big_sepL_lookup with "BIGGlvlt2") as "H"; [done|].
        iDestruct "H" as (?) "(el✓eVl' & %eVlEV & _)".
        iDestruct (OmoEinfo_agree with "el✓eVl el✓eVl'") as %<-. iClear "el✓eVl'".
        repeat iExists _. iFrame "Ml● omol↦". rewrite decide_False; [|lia].

        iAssert (LastNodeLinkInv glvl.1.1 (omo_write_op omok) V1)%I with "[]" as "#Linklt".
        { repeat iExists _. iFrame "el✓eVl". rewrite eVlEV. done. }
        iFrame "Linklt". destruct i.
        * iFrame. repeat iExists _. iFrame "el✓eVl". rewrite eVlEV. iSplit; [done|].
          simpl. iFrame.
        * iDestruct "Hi" as "[H1 H2]". iFrame.
    - iApply big_sepS_singleton. repeat iExists _. iFrame "Tlh HMlh".
      iSplitR; last iSplitR "Mmₕ● omomₕ↦ Hγmwₕ● BIGGlvlh1 lh↪γp"; last iSplitL "Mmₕ● omomₕ↦ Hγmwₕ●".
      + iPureIntro. rewrite !list_lookup_fmap H0Glvlh EQlenGlvlh. split_and!; try done.
        rewrite decide_True; [|lia]. done. lia.
      + iSplitR; last iSplitR; last iSplitR.
        * iExists _. iFrame "OPlh". simpl. done.
        * repeat iExists _. iFrame "HMlh₃ ⊒Mmₕ@V1".
        * iDestruct (view_at_objective_iff _ V1 with "BIGGlvlh2") as "Res".
          iAssert (@{V1} ⊒V1)%I with "[]" as "⊒V1@V1"; [done|].
          iCombine "Res ⊒V1@V1" as "Res'".
          iApply (view_at_mono with "Res'"); [done|].
          iIntros "[#BIG #⊒V1]".
          iApply (big_sepL_impl with "BIG"). iModIntro.
          iIntros (???) "H". iDestruct "H" as (?) "(_ & _ & Seen)".
          iDestruct (view_at_elim with "⊒V1 Seen") as "Seen'". done.
        * iExists 1%Qp. rewrite EQlenGlvlh Nat.add_sub. iFrame.
      + repeat iExists _. iFrame "HMlh₃ Mmₕ● omomₕ↦ Hγmwₕ●". iSplitR; [iPureIntro; simpl; lia|]. iSplitL; [|done].
        repeat iExists _. iFrame "emₕ✓eVmₕ". iSplitR; [iPureIntro; rewrite eVmₕEV; done|].
        iEval (rewrite decide_True; [|lia]).

        have [x Hx] : is_Some (OL !! 0).
        { rewrite lookup_lt_is_Some.
          apply (f_equal length) in EQOL as EQlen.
          rewrite !fmap_length seq_length in EQlen. lia. }

        iDestruct (big_sepL_lookup with "BIG1") as "H"; [exact Hx|].
        iDestruct "H" as "(%EQx11 & Seen & HB & _ & _ & GN & GL◯ & links◯ & _)".
        iDestruct (big_sepL_lookup with "BIG9") as "ELEM"; [exact Hx|].
        iEval (rewrite (_: x.1.1 = lb); [|lia]) in "ELEM".
        iExists 0,V1. iEval (rewrite bool_decide_false; [|lia]). iSplitL; [|iPureIntro; done].

        iExists _,_,_,_,_,0. iFrame "ELEM GN links◯". iSplitL; [|done].
        iDestruct (mono_list_idx_own_get with "GL◯") as "$". done.
      + iAssert ([∗ list] k↦_ ∈ Glvlh, match k with | 0 => ⎡lh ↪[γp] 0⎤ | S _ => emp end)%I with "[lh↪γp]" as "BIG".
        { destruct Glvlh; [done|]. simpl. iFrame. done. }
        iCombine "BIGGlvlh1 BIG" as "BIG". rewrite -big_sepL_sep.

        iApply (big_sepL_impl with "BIG"). iModIntro. iIntros (i glvl Hglvl) "H".
        iDestruct "H" as "[(%eVl & Ml● & omol↦ & Hi) Hi']".
        iDestruct (OmoEinfo_get _ _ _ _ _ _ 0 with "Ml●") as "#el✓eVl"; [done|].
        iDestruct (big_sepL_lookup with "BIGGlvlh2") as "H"; [done|].
        iDestruct "H" as (?) "(el✓eVl' & %eVlEV & _)".
        iDestruct (OmoEinfo_agree with "el✓eVl el✓eVl'") as %<-. iClear "el✓eVl'".
        repeat iExists _. iFrame "Ml● omol↦". rewrite decide_True; [|lia].

        iAssert (NodeLevelLinkInv γr γkn γgn glvl.1.1 glvl.1.2 lb (omo_write_op omok) lb 0 V1 i lh lh)%I
          with "[]" as "#Linklh".
        { iApply big_sepL_singleton. repeat iExists _. iFrame "el✓eVl".
          iSplit. { iPureIntro. rewrite eVlEV. split; [done|]. by left. }
          iSplit; [done|]. iSplit. { iEval (rewrite decide_False; [|lia]). done. }
          iSplit. { repeat iExists _. iFrame "HMlt". }
          iSplit. { iExists _. iFrame "Tlt". }
          iSplit. { iPureIntro. rewrite EQlenGlvlt. split_and!; try done; [|lia]. apply lookup_lt_Some in Hglvl. lia. }
          destruct i; [|done].
          rewrite H0Glvlh in Hglvl. inversion Hglvl. subst glvl. clear Hglvl. simpl.
          iSplit; [iPureIntro; lia|]. iFrame "⊒elh0@V1 EInv⊒elh0@V1". iSplitL; last iSplitL.
          - iExists _. iFrame "Tlt elh↦ₗγlt".
          - rewrite bool_decide_false; [|lia]. iExists V1. iSplit; [|done].
            have [x Hx] : is_Some (OL !! 0).
            { rewrite lookup_lt_is_Some. apply (f_equal length) in EQOL.
              rewrite /Zseq !fmap_length seq_length in EQOL. lia. }
            iDestruct (big_sepL_lookup with "BIG1") as "H"; [done|].
            iDestruct "H" as "(%EQx11 & Seen & HB & _ & _ & GN & GL◯ & links◯ & _)".
            iDestruct (big_sepL_lookup with "BIG9") as "ELEM"; [done|].
            rewrite EQx11 (_: (lb + 0%nat = lb)%Z); [|lia].
            iDestruct (mono_list_idx_own_get 0 with "GL◯") as "IDX"; [done|].
            do 5 iExists _. iExists 0. iFrame "ELEM GN IDX links◯". done.
          - iApply big_sepL_forall. iIntros (i x Hx).
            apply lookup_lt_Some in Hx as LTi. rewrite /Zseq fmap_length seq_length in LTi.
            have Hx' : Zseq lb (ub - 1) !! (S i) = Some x.
            { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia].
              simpl. rewrite /Zseq list_lookup_fmap lookup_seq_lt in Hx; [|lia].
              simpl in Hx. rewrite (_: (S i + lb = i + (lb + 1))%Z); [|lia]. done. }
            have [y Hy] : is_Some (OL !! (S i)).
            { apply (f_equal ((!!) (S i))) in EQOL. rewrite Hx' in EQOL.
              apply lookup_lt_Some in EQOL. rewrite !fmap_length in EQOL.
              rewrite lookup_lt_is_Some. done. }
            apply (f_equal ((!!) (S i))) in EQOL as Hx''.
            rewrite Hx' in Hx''. rewrite !list_lookup_fmap Hy in Hx''. inversion Hx''. subst x. clear Hx''.

            iDestruct (big_sepL_lookup with "BIG1") as "H"; [done|].
            iDestruct "H" as "(%EQy11 & Seen & HB & _ & _ & GN & GL◯ & links◯ & _)".
            iDestruct (big_sepL_lookup with "BIG9") as "ELEM"; [done|].

            iExists 0,V1. iSplit; [|done].
            iDestruct (mono_list_idx_own_get 0 with "GL◯") as "IDX"; [done|].
            do 5 iExists _. iExists 0. iFrame "ELEM GN IDX links◯". done. }

        iFrame "Linklh". destruct i.
        * iFrame "Hi". repeat iExists _. iFrame "el✓eVl". rewrite eVlEV. iSplit; [done|].
          simpl. iFrame.
        * iDestruct "Hi" as "[H1 H2]". iFrame. }

  set LP := [lh; lt].
  iAssert (LatestPath γkn γr γp γgn LP)%I with "[BIG6 BIG8 PBlt Hγwh●]" as "HLP".
  { subst LP. rewrite /LatestPath /=. iSplitL; last first.
    { iSplit; [|done]. iIntros (??). done. }

    iIntros (??). inversion H. subst node'. clear H.
    iDestruct (big_sepL_lookup with "BIGGlvlh2") as "H"; [done|].
    iDestruct "H" as (eVlh) "(elh✓eVlh & %eVlhEV & _)".
    repeat iExists _. iFrame "Tlh Tlt elh✓eVlh PBlt Hγwh●".
    rewrite eVlhEV. iSplit; [done|]. iSplit; [simpl;done|]. iSplit; [done|]. iSplit; [done|].
    iSplit. { repeat iExists _. iFrame "HMlh". rewrite list_lookup_fmap H0Glvlh. done. }
    iSplit. { repeat iExists _. iFrame "HMlt". } iSplit; [iPureIntro; lia|].

    iCombine "BIG1 BIG6" as "BIG". rewrite -big_sepL_sep.
    iCombine "BIG BIG8" as "BIG". rewrite -big_sepL_sep.
    iCombine "BIG BIG9" as "BIG". rewrite -big_sepL_sep.
    rewrite -EQOL. do 2 iApply big_sepL_fmap. iApply (big_sepL_impl with "BIG"). iModIntro.
    iIntros (???) "[[[(%Pures & #⊒M & #HB & _ & _ & #GN & #GL◯ & #links◯ & _) GL●] links●] #ELEM]". des.
    iExists [(x.2.2,(false,V1))]. iSplitL.
    - repeat iExists _. iFrame "ELEM GN GL● links●".
      iPureIntro. split_and!; try done.
      destruct (bool_decide (x.1.1 = lb)); [|done].
      apply Forall_singleton. done.
    - iPureIntro. rewrite Pures. destruct k.
      + rewrite decide_True; [|lia]. simpl. lia.
      + rewrite decide_False; [|lia]. exists V1. done. }

  iAssert (LnodeInv LP ub)%I with "[]" as "#HLnode".
  { repeat iExists _. iFrame "HMlt". done. }

  have VALdom : dom_valid (dom kN) lb ub.
  { rewrite /dom_valid. intros. subst kN. rewrite dom_list_to_map_L elem_of_list_to_set elem_of_list_lookup.
    apply (f_equal ((!!) (Z.to_nat (z - lb)))) in EQOL.
    rewrite /Zseq (list_lookup_fmap _ (seq 0 _)) lookup_seq_lt /= in EQOL; [|lia].
    rewrite (_: (Z.to_nat (z - lb) + lb)%Z = z) in EQOL; [|lia]. by eexists. }

  iMod (inv_alloc (queueN N) _ (QueueInternalInv γg lh) with "[-HΦ BIG3 BIG4]") as "#SInv".
  { iNext. do 8 iExists _. iExists {[γlt; γlh]},_,{[lt; lh]},_.
    iFrame "Hγg Hγr Hγkn HkN Hnodes HLP HLnode Hγgn".
    rewrite gset_to_gmap_union_singleton {1}(_: {[lh]} = {[lh]} ∪ ∅); [|set_solver-].
    rewrite gset_to_gmap_union_singleton gset_to_gmap_empty. iFrame "Hγp". iSplit; last (iPureIntro; split_and!; try done).
    - iApply big_sepM_insert; [by rewrite lookup_insert_ne|]. iFrame "#".
      iApply big_sepM_insert; [done|]. iFrame "#". done.
    - rewrite /LP_valid. intros. set_solver.
    - set_solver-.
    - lia. }

  iModIntro. iApply ("HΦ" $! γg lh V1). iFrame "⊒V1".
  iSplitR; [iPureIntro; done|]. iSplitR. { repeat iExists _. iFrame "Hγg". }
  iSplitR. { repeat iExists _. iFrame "Hγg". iPureIntro. lia. }

  iCombine "BIG1 BIG3" as "BIG". rewrite -big_sepL_sep.
  iCombine "BIG BIG4" as "BIG". rewrite -big_sepL_sep.
  iCombine "BIG BIG9" as "BIG". rewrite -big_sepL_sep.
  iClear "BIG1 BIG9". rewrite -(take_drop 1 OL).
  iDestruct (big_sepL_app with "BIG") as "[_ BIG]".
  rewrite (_: length (take 1 OL) = 1); last first.
  { rewrite take_length. apply (f_equal length) in EQOL.
    rewrite /Zseq !fmap_length seq_length in EQOL. lia. }

  have [i EQi] : ∃ i, i = Z.to_nat (ub - lb - 1) by eexists.
  rewrite (_: Zseq (lb + 1) (ub - 1) = take i (Zseq (lb + 1) (ub - 1))); last first.
  { rewrite take_ge; [done|]. rewrite /Zseq fmap_length seq_length. lia. }
  rewrite (_: drop 1 OL = take i (drop 1 OL)); last first.
  { rewrite take_ge; [done|]. rewrite drop_length.
    apply (f_equal length) in EQOL. rewrite /Zseq !fmap_length seq_length in EQOL.
    rewrite EQi EQOL. lia. }

  clear EQi. iInduction i as [|i] "IH".
  { rewrite !take_0. iApply big_sepL_nil. done. }

  destruct (le_lt_dec (Z.to_nat (ub - lb - 1)) i) as [CONDi|CONDi].
  { rewrite take_ge; last first.
    { rewrite drop_length. apply (f_equal length) in EQOL.
      rewrite /Zseq !fmap_length seq_length in EQOL. lia. }
    rewrite take_ge; last first.
    { rewrite /Zseq fmap_length seq_length. lia. }
    rewrite take_ge; last first.
    { rewrite drop_length. apply (f_equal length) in EQOL.
      rewrite /Zseq !fmap_length seq_length in EQOL. lia. }
    rewrite take_ge; last first.
    { rewrite /Zseq fmap_length seq_length. lia. }
    iApply ("IH" with "BIG"). }

  have [x Hi] : is_Some ((drop 1 OL) !! i).
  { rewrite lookup_lt_is_Some drop_length.
    apply (f_equal length) in EQOL.
    rewrite /Zseq !fmap_length seq_length in EQOL. lia. }
  destruct x as [[?[??]][??]].
  erewrite (take_S_r (drop 1 OL) i); [|done].
  iDestruct (big_sepL_snoc with "BIG") as "[BIG H]". simpl.
  iDestruct "H" as "[[[(_ & #⊒Mk@V1 & _) M●] WCOMMIT] #k↪γ]".
  iDestruct ("IH" with "BIG") as "BIG".

  have Hi' : Zseq (lb + 1) (ub - 1) !! i = Some z.
  { rewrite lookup_drop in Hi.
    apply (f_equal ((!!) (1 + i))) in EQOL as Hi'.
    do 2 rewrite list_lookup_fmap in Hi'.
    rewrite Hi /= in Hi'. symmetry in Hi'.

    rewrite /Zseq list_lookup_fmap lookup_seq_lt in Hi'; [|lia].
    inversion Hi'. subst z.
    rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia].
    simpl. rewrite (_: i + (lb + 1) = S i + lb)%Z; [|lia]. done. }
  erewrite take_S_r; [|done].
  iApply big_sepL_snoc. iFrame "BIG". iSplitL. { repeat iExists _. iFrame "∗#". }
  repeat iExists _. iFrame "Tlh Iγh SInv Hγg k↪γ ⊒V1".
  iDestruct (view_at_elim with "⊒V1 ⊒Mk@V1") as "$".
  iDestruct (view_at_elim with "⊒V1 ⊒Mlh0") as "$". iSplitL.
  - repeat iExists _. iFrame "HMlh".
  - iPureIntro. apply lookup_Zseq_Some in Hi'. lia.
Qed.

End Queue_new.
