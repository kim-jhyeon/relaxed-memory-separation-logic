From iris.algebra Require Import excl_auth gset.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth gmap agree.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.lang Require Import notation.
From gpfsl.logic Require Import new_delete logatom invariants proofmode atomics readonly_ptsto.
From gpfsl.examples.smr.rcu Require Import traversal_spec traversal_proof.
From gpfsl.examples Require Import set_helper uniq_token.

Require Import iris.prelude.options.

Section Client.
  Context `{!noprolG Σ, !atomicG Σ, !rcu_traversal_fullG Σ, !ghost_varG Σ bool, !ro_ptstoG Σ}.

  Implicit Types
    (d r n : loc) (ζ : absHist) (γd γr γb : gname) (ar an : aid).

  Local Notation iProp := (iProp Σ).
  Local Notation vProp := (vProp Σ).
  Local Open Scope nat_scope.

  (* Namespaces that we will use *)
  Definition invN := nroot .@ "invN". (* Invariant *)
  Definition rcuN := nroot .@ "rcuN". (* RCU *)

  (* Import the proof of RCU traversal specification *)
  Program Definition rcu := @rcu_traversal_impl rcuN Σ _ _ _ _.
  Next Obligation. solve_ndisj. Qed.

  Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
    destruct x : typeclass_instances.

  Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
    destruct x : typeclass_instances.

  Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
    destruct x : typeclass_instances.

  (* Our simple code to verify (`prog`) describes a situation where
     we first initialize a linked list with a single node

                root (r) ---→ node (n)

     and two threads try to (1) read an internal value stored in `n` and
     (2) remove `n` from `r` by CASing on the `r` to #0 (NULL).

     In this example, a thread who succeeds the operation (2) will
     execute `rcu_domain_retire` on the node `n` to reclaim the node,
     and the operation (1) is guaranteed to be safe due to RCU. *)

  Definition remove_node_inner : val :=
    λ: ["dom"; "r"],
      let: "n" := !ʳˡˣ "r" in
      if: "n" = #0
      then
        (* The node is already removed *)
        #☠
      else
        (* Otherwise, access to this node is protected by RCU.
           So, the read operation below is safe *)
        let: "dummy" := ! "n" in
        (* Try removing this node from the root *)
        if: casʳˡˣ("r", "n", #0)
        then
          (* We removed it. Now retire this node *)
          rcu.(rcu_domain_retire) ["dom"; "n"; #1]
        else
          (* Someone else has already removed it *)
          #☠.

  Definition remove_node : val :=
    λ: ["dom"; "r"],
      let: "guard" := rcu.(guard_new) ["dom"] in
      rcu.(guard_activate) ["guard"];; (* Start the critical section *)
      remove_node_inner ["dom"; "r"];;
      rcu.(guard_drop) ["guard"];; (* Finish the critical section and remove this guard *)
      #☠.

  Definition prog : expr :=
    (* Initialize the RCU domain *)
    let: "dom" := rcu.(rcu_domain_new) [] in

    (* Initialize a simple linked list structure *)
    let: "r" := new [ #1] in (* Root *)
    let: "n" := new [ #1] in (* Node *)
    "n" <- #0;; (* This node is initially unmarked *)
    "r" <- "n";; (* The root is initially pointing to this node *)

    (* Now, the two threads will try to remove this node from the root *)
    Fork (remove_node ["dom"; "r"]);; remove_node ["dom"; "r"].

  (* Now we define the invariant to prove verify this client code.

     Parameters:
     - γd: Unique identifier of the RCU system
     - γb: Unique identifier of a ghost resource holding a boolean variable
     - ar: Allocation ID of the root
     - an: Allocation ID of the node `n`
     - Vi: The thread view just before executing `Fork`
  *)
  Definition clientInv γd γb ar an Vi : vProp :=
    ∃ Har (b : bool),
      (* RCU predicates for the root node *)
      rcu.(traversal_spec.RcuPointsTo) γd ar Har ∗
      @{Vi} rcu.(traversal_spec.RcuPointedBy) γd ar ∅ ∗ (* Root node is not pointed by any node *)

      (* This is a ghost resource which shares a boolean value `b` with
         `root_res` (physical resource of the root node protected by RCU).
         `b` = true iff the node `n` is detached from the root node  *)
      ⎡ ghost_var γb (1/2)%Qp b ⎤ ∗

      if b
      then emp (* The node `n` is detached from the root: we don't need any further invariant *)
      else
        (* The node `n` is not detached from the root *)
        (* The root node is pointing to the node `n` *)
        ⌜ Har = [Some an] ⌝ ∗
        (* The node `n` is pointed by the 0th edge from the root node *)
        @{Vi} rcu.(traversal_spec.RcuPointedBy) γd an {[(ar, 0)]}.
  Local Instance clientInv_objective γd γb ar an Vi : Objective (clientInv γd γb ar an Vi).
  Proof. apply _. Qed.
  Local Instance clientInv_timeless γd γb ar an Vi : Timeless (clientInv γd γb ar an Vi).
  Proof. apply _. Qed.

  (* To use our RCU specification, we need to define `rcutype` for each node protected by RCU.
     It consists of:
     - ty_res: Physical resource (e.g., points-to) managed by RCU
     - ty_size: Size of memory block
     - rty_linked: Link observation predicate
  *)

  (* Physical resource of the root node at location `r` with allocation ID `a`, protected by RCU *)
  Definition root_res n γr γb ti Vi (r : loc) (a : aid) : vProp :=
    ∃ ζ,
      (* Atomic points-to resource (_ at↦ _) for the root node.
         ζ is current history of written messages in this node,
         and its initial value (at timestamp `ti`) is `n`.

         Details about atomic points-to and its related resources
         can be found in both `gpfsl/logic/atomic_preds.v` and
         the original paper that introduces this concept
         (https://doi.org/10.1145/3519939.3523451, §5.3). *)
      r at↦{γr} ζ ∗ ⌜ ζ !! ti = Some (#n, Vi) ∧ dom ζ ⊆ {[ti; (ti + 1)%positive]} ⌝ ∗ ⎡ hist_inv ⎤ ∗

      (* If someone has removed this node, then it should have written the
         value `0` to the timestamp `ti+1`. *)
      match (ζ !! (ti + 1)%positive) with
      | Some (v, V) => ⎡ ghost_var γb (1/2)%Qp true ⎤ ∗ ⌜ v = #0 ⌝
      | None => ⎡ ghost_var γb (1/2)%Qp false ⎤
      end.

  (* Link observation predicate for the `i`th edge from the root node with allocation ID `a` *)
  Definition root_link_obs r γr ti n Vi (a : aid) (i : nat) : vProp :=
    (if decide (i = 0)
    then
      (* 0th edge is the initial value stored at timestamp `ti`.
         `_ sn⊒ _` asserts an observation of messages
         and is defined in `gpfsl/logic/atomic_preds.v`. *)
      r sn⊒{γr} {[ti := (#n, Vi)]}
    else
      (* 1st edge is the next value storing `0` *)
      ∃ V, r sn⊒{γr} {[(ti + 1)%positive := (#0, V)]})%I.

  Program Definition root_type n γr γb ti Vi : smr.common.type Σ := {|
    ty_res := root_res n γr γb ti Vi;
    ty_unlinked := (λ _ _, emp)%I; (* Not used *)
    ty_size := 1; (* Size of memory block *)
  |}.
  Next Obligation.
    (* We need to prove that `root_res` can produce a non-atomic points-to resource,
       which is what we need when deallocating a node *)
    intros. iIntros "(% & r↦ & _ & #HINV & _)".
    iMod (AtomicPtsTo_to_na with "HINV r↦") as "H"; [solve_ndisj|].
    iDestruct "H" as (??) "[r↦ _]".

    iModIntro. iExists [v]. iSplitR; [done|].
    rewrite own_loc_na_vec_singleton. iFrame "r↦".
  Qed.

  Program Definition root_rtype r n γr γb ti Vi : rcutype Σ := {|
    rty_ty := root_type n γr γb ti Vi;
    rty_linked := root_link_obs r γr ti n Vi;
  |}.
  Next Obligation.
    (* Need to prove that `root_link_obs` is persistent *)
    intros. rewrite /root_link_obs.
    destruct (decide (n0 = 0)); apply _.
  Qed.

  (* Physical resource of the node `n` with allocation ID `a` *)
  Definition node_res γn (n : loc) (a : aid) : vProp :=
    (* Read-only points-to resource for the node `n`
       See `gpfsl/logic/readonly_ptsto.v` for more details about the read-only points-to *)
    n ro↦{γn} #0.

  Program Definition node_type γn : smr.common.type Σ := {|
    ty_res := node_res γn;
    ty_unlinked := (λ _ _, emp)%I; (* Not used *)
    ty_size := 1; (* Size of memory block *)
  |}.
  Next Obligation.
    intros. iIntros "n↦".
    iDestruct (ROPtsTo_to_na with "n↦") as "n↦".
    iModIntro. iExists [ #0]. iSplitR; [done|].
    rewrite own_loc_na_vec_singleton. iFrame "n↦".
  Qed.

  Program Definition node_rtype γn : rcutype Σ := {|
    rty_ty := node_type γn;
    (* We don't need a link observation predicate for the node `n` since
       traversal stops at this node and we will not protect another node by
       reading from this node *)
    rty_linked := (λ _ _, emp)%I;
  |}.

  (* Proof of `remove_node` *)
  Lemma remove_node_spec tid d r n γr γn γd γb ar an Vi ti :
    {{{ (* Main invariant *)
        inv invN (clientInv γd γb ar an Vi) ∗
        (* Observation of `Vi` *)
        ⊒Vi ∗
        (* RCU resources *)
        rcu.(traversal_spec.RcuDomain) γd d ∗
        rcu.(traversal_spec.RcuBlockInfo) γd r ar (root_rtype r n γr γb ti Vi) ∗
        rcu.(traversal_spec.RcuBlockInfo) γd n an (node_rtype γn) ∗
        rcu.(traversal_spec.RcuPointsToSnap) γd ar 0 (Some an) ∗
        (* Observation of initial values written to the root and the node *)
        r sn⊒{γr} {[ti := (#n, Vi)]} ∗
        n ro⊒{γn} #0 }}}
      remove_node [ #d; #r] @ tid; ⊤
    {{{ RET #☠; True }}}.
  Proof using All.
    iIntros (Φ) "(#Inv & #⊒Vi & #Dom & #BIr & #BIn & #ar↦an & #r⊒ti & #n⊒) HΦ".
    wp_lam.

    (* Execute `rcu_guard_new` *)
    wp_apply (rcu.(traversal_spec.guard_new_spec) with "Dom"); [done|].
    iIntros (g) "G". wp_let.

    (* Execute `rcu_guard_activate` and start the critical section *)
    wp_apply (rcu.(traversal_spec.guard_activate_spec) with "Dom G").
    iIntros (γg lV) "G". wp_seq. wp_lam. wp_bind (!ʳˡˣ _)%E.

    (* Inv access: read from the root *)
    iInv "Inv" as ">H" "Hclose".
    iDestruct "H" as (Har1 b1) "(Har↦ & Har← & Hγb & CASEb1)".

    (* Using the `RcuPointedBy` of the root node, we can protect it *)
    iMod (rcu.(traversal_spec.Guard_protect_RcuPointedBy)
      with "Dom G BIr Har←") as "(G & Har← & #GBIr)"; [solve_ndisj|].

    (* Case analysis: Does the link view `lV` includes
       observation of the new value (`0` on the root)? *)
    destruct (decide (Some 1 ⊑ lV !! ar)) as [LelVar|LelVar].
    { (* Case 1: The link view includes observation of the new value *)
      (* In this case, we should be able to read `0` from the root and finish *)

      (* Get the observation of the new value using the `Guard_seen_linked` rule *)
      iAssert (|={_}=> rcu.(traversal_spec.Guard) γd γg g lV ∗ ∃ Vm, r sn⊒{γr} {[(ti + 1)%positive := (#0, Vm)]})%I
        with "[G]" as ">[G [%Vm #r⊒sti]]".
      { destruct (lV !! ar) as [i|] eqn:lVar; [|done].
        have Lei : 1 ≤ i by inversion LelVar; lia.

        iDestruct (view_at_intro with "BIr") as (V) "[_ BIr@V]".
        iMod (rcu.(traversal_spec.Guard_seen_linked) with "G BIr@V") as "[G Seen]".
        { solve_ndisj. } { done. }
        iEval (rewrite /= /root_link_obs decide_False; [|lia]) in "Seen".
        iDestruct "Seen" as (Vm) ">Seen".

        iModIntro. iFrame "G Seen". }

      (* Now temporarily access the physical resource of the root node protected by RCU *)
      iMod (rcu.(traversal_spec.Guard_acc) with "GBIr G") as "H"; [solve_ndisj|].
      iDestruct "H" as (V0) "[RES Close]".
      iDestruct (view_join_elim' with "RES ⊒Vi") as (V0') "(#⊒V0' & %LeViV' & RES)".
      iEval (rewrite view_at_later) in "RES".
      iDestruct "RES" as (ζ1) "(>r↦ & >[%ζ1ti %DOMζ1] & #HINV & >Hγb')".
      iEval (rewrite view_at_objective_iff) in "HINV Hγb'".

      (* Apply a rule for atomic read instruction *)
      wp_apply (AtomicSeen_relaxed_read with "[$r↦ $r⊒sti $⊒V0']"); [solve_ndisj|].
      iIntros (t1 v1 Vl1 V1 ζ1') "(Pures & #⊒V1 & _ & _ & r↦)".
      iDestruct "Pures" as %(Subζ1' & ζ1't1 & CONDt1 & LeV0'V1).

      (* Prove that we read the value `0` from the timestamp `ti + 1` *)
      iAssert (⌜ t1 = (ti + 1)%positive ∧ v1 = #0 ∧ Vl1 = Vm ⌝)%I with "[-]" as %(-> & -> & ->).
      { have LEstit1 : (ti + 1 ≤ t1)%positive.
        { apply CONDt1. rewrite lookup_singleton. done. }

        have t1IN : t1 ∈ dom ζ1' by rewrite elem_of_dom ζ1't1.
        apply (elem_of_weaken _ _ (dom ζ1)) in t1IN; last first.
        { apply subseteq_dom. set_solver +Subζ1'. }
        eapply elem_of_weaken in t1IN; [|exact DOMζ1].
        rewrite elem_of_union !elem_of_singleton in t1IN.
        destruct t1IN as [-> | ->]; [lia|].

        eapply lookup_weaken_inv in ζ1't1 as H; last first.
        { destruct Subζ1' as [Sub _]. exact Sub. } { rewrite lookup_singleton. done. }
        inversion H. subst v1 Vl1. clear H.

        iPureIntro. done. }

      (* Return the RCU-protected physical resource and get the guard *)
      iMod ("Close" with "[r↦ Hγb']") as "G".
      { rewrite view_join_later. iNext.
        iApply (view_join_intro_at with "[-] ⊒V1").
        repeat iExists _. iFrame "r↦ HINV Hγb'". iPureIntro. done. }
      iModIntro.

      (* Close the invariant *)
      iMod ("Hclose" with "[Har↦ Har← Hγb CASEb1]") as "_".
      { iNext. repeat iExists _. iFrame "Har↦ Har← Hγb CASEb1". }

      iModIntro. wp_let. wp_op. wp_if. wp_seq.

      (* Execute `guard_drop` to deallocate the guard *)
      wp_apply (rcu.(traversal_spec.guard_drop_spec) with "Dom G").
      iIntros "_". wp_pures. by iApply "HΦ". }

    (* Case 2: The link view does not include observation of the new value *)
    (* In this case, the node `n` is reachable (i.e., readable) from the root and RCU protects access to the node `n` *)

    (* Protect the node `n` using the `Guard_protect_RcuPointsTo` rule *)
    iMod (rcu.(traversal_spec.Guard_protect_RcuPointsTo) with "Dom G GBIr ar↦an BIn") as "[G #GBIn]".
    { solve_ndisj. }
    { destruct (lV !! ar) as [i|] eqn:lVar; [|done].
      destruct (decide (i = 0)) as [->|NZi]; [done|].
      exfalso. apply LelVar.
      have Le : 1 ≤ i by lia. done. }

    (* Temporarily access the physical resource of the root node protected by RCU *)
    iMod (rcu.(traversal_spec.Guard_acc) with "GBIr G") as "H"; [solve_ndisj|].
    iDestruct "H" as (V0) "[RES Close]".
    iDestruct (view_join_elim' with "RES ⊒Vi") as (V0') "(#⊒V0' & %LeViV' & RES)".
    iEval (rewrite view_at_later) in "RES".
    iDestruct "RES" as (ζ1) "(>r↦ & >[%ζ1ti %DOMζ1] & #HINV & >Hγb')".
    iEval (rewrite view_at_objective_iff) in "HINV Hγb'".

    (* Apply a rule for atomic read instruction *)
    wp_apply (AtomicSeen_relaxed_read with "[$r↦ $r⊒ti $⊒V0']"); [solve_ndisj|].
    iIntros (t1 v1 Vl1 V1 ζ1') "(Pures & #⊒V1 & _ & _ & r↦)".
    iDestruct "Pures" as %(Subζ1' & ζ1't1 & CONDt1 & LeV0'V1).

    (* We can read a value at timestamp either `ti` or `ti+1` *)
    have CASEt1 : t1 = ti ∨ (t1 = ti + 1)%positive.
    { have t1IN : t1 ∈ dom ζ1' by rewrite elem_of_dom ζ1't1.
      apply (elem_of_weaken _ _ (dom ζ1)) in t1IN; last first.
      { apply subseteq_dom. set_solver +Subζ1'. }
      eapply elem_of_weaken in t1IN; [|exact DOMζ1].
      rewrite elem_of_union !elem_of_singleton in t1IN. done. }

    (* Case analysis: Did we read from `ti` or `ti+1`? *)
    destruct CASEt1 as [-> | ->]; last first.
    { (* Case 1: We read from the timstamp `t1+1`. Then the value we read is `0`. *)
      apply (lookup_weaken _ ζ1) in ζ1't1 as ζ1t1; [|set_solver +Subζ1'].
      iAssert (⌜ v1 = #0 ⌝)%I with "[-]" as %->.
      { iEval (rewrite ζ1t1) in "Hγb'".
        iDestruct "Hγb'" as "[_ ->]". iPureIntro. done. }

      (* Return the RCU-protected physical resource and get the guard *)
      iMod ("Close" with "[r↦ Hγb']") as "G".
      { rewrite view_join_later. iNext.
        iApply (view_join_intro_at with "[-] ⊒V1").
        repeat iExists _. iFrame "r↦ HINV Hγb'". iPureIntro. done. }
      iModIntro.

      (* Close the invariant *)
      iMod ("Hclose" with "[Har↦ Har← Hγb CASEb1]") as "_".
      { iNext. repeat iExists _. iFrame "Har↦ Har← Hγb CASEb1". }

      iModIntro. wp_let. wp_op. wp_if. wp_seq.

      (* Execute `guard_drop` to deallocate the guard *)
      wp_apply (rcu.(traversal_spec.guard_drop_spec) with "Dom G").
      iIntros "_". wp_pures. by iApply "HΦ". }

    (* Case 2: We read from the timstamp `t1`. Then the value we read is `n`. *)
    iAssert (⌜ v1 = #n ∧ Vl1 = Vi ⌝)%I with "[-]" as %[-> ->].
    { apply (lookup_weaken _ ζ1) in ζ1't1 as ζ1t1; [|set_solver +Subζ1'].
      rewrite ζ1ti in ζ1t1. inversion ζ1t1. subst v1 Vl1. iPureIntro. done. }

    (* Return the RCU-protected physical resource and get the guard *)
    iMod ("Close" with "[r↦ Hγb']") as "G".
    { rewrite view_join_later. iNext.
      iApply (view_join_intro_at with "[-] ⊒V1").
      repeat iExists _. iFrame "r↦ HINV Hγb'". iPureIntro. done. }
    iModIntro.

    (* Close the invariant *)
    iMod ("Hclose" with "[Har↦ Har← Hγb CASEb1]") as "_".
    { iNext. repeat iExists _. iFrame "Har↦ Har← Hγb CASEb1". }

    iModIntro. wp_pures. wp_bind (! _)%E.

    (* We read from the node `n`. We can get physical resource for the node `n`
       using the `Guard_acc` rule since we already protected the node *)
    iMod (rcu.(traversal_spec.Guard_acc) with "GBIn G") as "H"; [solve_ndisj|].
    iDestruct "H" as (V1') "[n↦ Close]".
    iDestruct (view_join_elim' with "n↦ ⊒V1") as (V1'') "(#⊒V1'' & %LeV1V1'' & n↦)".
    iEval (rewrite view_at_later /= /node_res) in "n↦".
    iDestruct "n↦" as ">n↦".

    (* Apply a rule for non-atomic read instruction *)
    wp_apply (ROSeen_read_non_atomic with "[$n↦ $n⊒ $⊒V1'']"); [solve_ndisj|].
    iIntros (V2) "([_ %LeV1''V2] & #⊒V2 & n↦)".

    (* Return the RCU-protected physical resource and get the guard *)
    iMod ("Close" with "[n↦]") as "G".
    { rewrite view_join_later. iNext.
      iApply (view_join_intro_at with "[-] ⊒V2"). iFrame "n↦". }
    iModIntro.

    wp_pures. wp_bind (casʳˡˣ(_,_,_))%E.

    (* Inv access: CAS on the root to detach the node `n` from the list *)
    iInv "Inv" as ">H" "Hclose".
    iDestruct "H" as (Har3 b3) "(Har↦ & Har← & Hγb & CASEb3)".

    (* Temporarily access the physical resource of the root node protected by RCU *)
    iMod (rcu.(traversal_spec.Guard_acc) with "GBIr G") as "H"; [solve_ndisj|].
    iDestruct "H" as (V2') "[RES Close]".
    iDestruct (view_join_elim' with "RES ⊒V2") as (V2'') "(#⊒V2'' & %LeV2V2'' & RES)".
    iEval (rewrite view_at_later) in "RES".
    iDestruct "RES" as (ζ3) "(>r↦ & >[%ζ3ti %DOMζ3] & _ & >Hγb')".
    iEval (rewrite view_at_objective_iff) in "Hγb'".

    (* Apply a rule for CAS *)
    iMod (rel_objectively_intro (⊒∅) tid with "[]") as "#⊒∅".
    { iApply objective_objectively. iApply monPred_in_bot. }
    iAssert (⌜ ∀ v, fst <$> ζ3 !! (ti + 1)%positive = Some v → v = #0 ⌝)%I with "[-]" as %CONDζ3sti.
    { iIntros (v ζ3sti).
      destruct (ζ3 !! (ti + 1)%positive) as [x|] eqn:ζ3sti'; [|done].
      destruct x as [v' V]. inversion ζ3sti. subst v'. clear ζ3sti.
      iDestruct "Hγb'" as "[_ ->]". iPureIntro. done. }
    wp_apply (AtomicSeen_CON_CAS _ _ _ _ _ _ _ (LitLoc n) #0 _ ∅ with "[$r↦ $r⊒ti $⊒V2'']"); try done.
    { solve_ndisj. }
    { intros t v CONDt ζ3t.
      have tIN : t ∈ dom ζ3.
      { rewrite elem_of_dom. destruct (ζ3 !! t) eqn:ζ3t'; try done. }
      eapply elem_of_weaken in tIN; [|exact DOMζ3].
      rewrite elem_of_union !elem_of_singleton in tIN.
      destruct tIN as [-> | ->].
      - rewrite ζ3ti in ζ3t. inversion ζ3t. subst v. clear ζ3t.
        exists (LitLoc n). split; [done|]. constructor.
      - apply CONDζ3sti in ζ3t. subst v.
        exists (LitInt 0). split; [done|]. constructor. }

    iIntros (b3' t3 v3 Vl3 V3 ζ3'' ζ3') "(Pures & #⊒V3 & #r⊒ζ3''@V3 & r↦ & CASE)".
    iDestruct "Pures" as %(Subζ3'' & ζ3''t3 & CONDt3 & LeV2''V3).

    (* Case analysis: Did CAS succeed? *)
    iDestruct "CASE" as "[CASE|CASE]".
    { (* Case 1: CAS failed. Just terminate the operation *)
      iDestruct "CASE" as "[(-> & %NEQnv3 & ->) _]".

      (* Return the RCU-protected physical resource and get the guard *)
      iMod ("Close" with "[r↦ Hγb']") as "G".
      { rewrite view_join_later. iNext.
        iApply (view_join_intro_at with "[-] ⊒V3").
        repeat iExists _. iFrame "r↦ HINV Hγb'". iPureIntro. done. }
      iModIntro.

      (* Close the invariant *)
      iMod ("Hclose" with "[Har↦ Har← Hγb CASEb3]") as "_".
      { iNext. repeat iExists _. iFrame "Har↦ Har← Hγb CASEb3". }

      iModIntro. wp_if. wp_seq.

      (* Execute `guard_drop` to deallocate the guard *)
      wp_apply (rcu.(traversal_spec.guard_drop_spec) with "Dom G").
      iIntros "_". wp_pures. by iApply "HΦ". }

    (* Case 2: CAS succeeded *)
    iDestruct "CASE" as "[[-> ->] (%Vw3 & (%ζ3st3 & %EQζ3' & %ζ3''st3 &
      %LeVl3Vw3 & %NEqVl3Vw3 & %NLeV3Vl3 & %NEqV2''V3 & _) & _)]".

    (* Prove that we wrote to the timestamp `ti+1` *)
    iAssert (⌜ t3 = ti ∧ Vl3 = Vi ⌝)%I with "[-]" as %[-> ->].
    { have t3IN : t3 ∈ dom ζ3''.
      { rewrite elem_of_dom ζ3''t3. done. }
      apply (elem_of_weaken _ _ (dom ζ3')) in t3IN; last first.
      { apply subseteq_dom. set_solver +Subζ3''. }
      rewrite EQζ3' dom_insert_L elem_of_union elem_of_singleton in t3IN.
      destruct t3IN as [EQ | t3IN]; [lia|].
      eapply elem_of_weaken in t3IN; [|exact DOMζ3].
      rewrite elem_of_union !elem_of_singleton in t3IN.

      have ζ3t3 : ζ3 !! t3 = Some (#n, Vl3).
      { apply (lookup_weaken _ ζ3') in ζ3''t3 as ζ3't3; [|set_solver +Subζ3''].
        rewrite EQζ3' lookup_insert_ne in ζ3't3; [|lia]. done. }

      destruct t3IN as [-> | ->].
      - rewrite ζ3ti in ζ3t3. inversion ζ3t3. subst Vl3. clear ζ3t3. iPureIntro. done.
      - have ζ3t3' : fst <$> ζ3 !! (ti + 1)%positive = Some #n by rewrite ζ3t3.
        apply CONDζ3sti in ζ3t3'. inversion ζ3t3'. }

    (* Update the boolean ghost variable from `false` to `true` *)
    iEval (rewrite ζ3st3) in "Hγb'".
    iDestruct (ghost_var_agree with "Hγb Hγb'") as %->.
    iCombine "Hγb Hγb'" as "Hγb".
    iMod (ghost_var_update true with "Hγb") as "[Hγb Hγb']".

    (* Return the RCU-protected physical resource and get the guard *)
    iMod ("Close" with "[r↦ Hγb']") as "G".
    { rewrite view_join_later. iNext.
      iApply (view_join_intro_at with "[-] ⊒V3").
      repeat iExists _. iFrame "r↦ HINV".
      iEval (rewrite EQζ3' lookup_insert). iFrame "Hγb'".
      iPureIntro. split_and!; try done.
      - rewrite lookup_insert_ne; [|lia]. done.
      - rewrite dom_insert_L. set_solver +DOMζ3. }
    iModIntro.

    (* Apply `RcuPointsTo_unlink` to remove the incoming link to the node `n` *)
    iDestruct "CASEb3" as "[-> Han←]".
    iDestruct (view_at_intro with "BIr") as (iV3) "[_ BIr@iV3]".
    iDestruct (view_at_elim with "⊒Vi Han←") as "Han←".
    iMod (rcu.(traversal_spec.RcuPointsTo_unlink) with "BIr@iV3 Har↦ Han← []") as "[Har↦ Han←]".
    { solve_ndisj. } { done. }
    { rewrite /= /root_link_obs /=.
      iDestruct (view_at_elim with "⊒V3 r⊒ζ3''@V3") as "r⊒ζ3''".
      iExists Vw3. iApply (AtomicSeen_mono with "r⊒ζ3''").
      - set_solver-.
      - rewrite map_singleton_subseteq_l. done. }
    iEval (rewrite /= difference_diag_L) in "Han←".

    (* And then apply `RcuPointedBy_detach` to get `RetirePerm` for the node `n` *)
    iMod (rcu.(traversal_spec.RcuPointedBy_detach) with "Han←") as "Perm".

    (* Close the invariant *)
    iMod ("Hclose" with "[Har↦ Har← Hγb]") as "_".
    { iNext. repeat iExists _. iFrame "Har↦ Har← Hγb". }

    iModIntro. wp_if.

    (* Execute `rcu_domain_retire` to retire the node `n` *)
    rewrite (_: LitInt 1 = LitInt 1%nat); last first.
    { rewrite (_: 1 = 1%nat)%Z; [|lia]. done. }
    wp_apply (rcu.(traversal_spec.rcu_domain_retire_spec) with "Dom BIn Perm"); [done|].
    iIntros "_". wp_seq.

    (* Execute `guard_drop` to deallocate the guard *)
    wp_apply (rcu.(traversal_spec.guard_drop_spec) with "Dom G").
    iIntros "_". wp_pures. by iApply "HΦ".
  Qed.

  (* Main proof of our example *)
  Lemma client_spec tid :
    {{{ True }}}
      prog @ tid; ⊤
    {{{ RET #☠; True }}}.
  Proof using All.
    iIntros (Φ) "_ HΦ". rewrite /prog.

    (* Execute `rcu_domain_new` to initialize the RCU system *)
    wp_apply rcu.(traversal_spec.rcu_domain_new_spec); [done|].
    iIntros (γd d) "#Dom". wp_let.

    (* Allocate the root *)
    wp_apply wp_new; [done|lia|done|].
    iIntros (r) "([†r|%] & r↦ & _)"; [|lia].
    iEval (rewrite own_loc_na_vec_singleton) in "r↦".
    wp_let.

    (* Allocate the node `n` *)
    wp_apply wp_new; [done|lia|done|].
    iIntros (n) "([†n|%] & n↦ & _)"; [|lia].
    iEval (rewrite own_loc_na_vec_singleton) in "n↦".
    wp_let.

    (* Intialize the nodes *)
    wp_write. wp_write. wp_apply wp_hist_inv; [done|].
    iIntros "#HINV". iApply fupd_wp.

    (* Intialize the invariant and ghost resources *)
    iCombine "Dom r↦ n↦" as "RES".
    iDestruct (view_at_intro with "RES") as (Vi) "[#⊒Vi (#Dom@Vi & r↦ & n↦)]".

    (* 1. Create a atomic points-to resource for the root node *)
    iAssert (|==> @{Vi} (∃ γr ti Vi', r at↦{γr} {[ti := (#n, Vi')]} ∗
      r sn⊒{γr} {[ti := (#n, Vi')]} ∗ ⊒Vi' ∗ ⌜ Vi ⊑ Vi' ⌝))%I with "[r↦]" as ">H".
    { iAssert (@{Vi} ⊒Vi)%I with "[]" as "⊒Vi@Vi"; [done|].
      iCombine "r↦ ⊒Vi@Vi" as "RES".
      rewrite -view_at_bupd. iApply (view_at_mono with "RES"); [done|].

      iIntros "[r↦ #⊒Vi]".
      iMod (AtomicPtsTo_CON_from_na_rel with "⊒Vi r↦") as (γr ti Vi') "(#⊒Vi' & #⊒Vi@Vi' & #r⊒ & r↦)".
      iEval (rewrite view_at_unfold monPred_at_in) in "⊒Vi@Vi'".
      iDestruct "⊒Vi@Vi'" as %LeViVi'.

      iModIntro. repeat iExists _. iFrame "r↦ r⊒ ⊒Vi'". iPureIntro. done. }
    iDestruct "H" as (γr ti Vi') "(r↦ & #r⊒@Vi & #⊒Vi'@Vi & %LeViVi')".
    iEval (rewrite view_at_unfold monPred_at_in) in "⊒Vi'@Vi".
    iDestruct "⊒Vi'@Vi" as %LeVi'Vi.
    have EQ : Vi' = Vi by solve_lat. subst Vi'. clear LeViVi' LeVi'Vi.
    iDestruct (view_at_elim with "⊒Vi r⊒@Vi") as "r⊒".

    (* 2. Create a read-only points-to resource for the node `n` *)
    iAssert (|==> @{Vi} (∃ γn, n ro↦{γn} #0 ∗ n ro⊒{γn} #0))%I
      with "[n↦]" as ">(%γn & n↦ & #n⊒@Vi)".
    { rewrite -view_at_bupd. iApply (view_at_mono with "n↦"); [done|].

      iIntros "n↦".
      iMod (ROPtsTo_from_na with "n↦") as (γn) "n↦".
      iDestruct (ROPtsTo_ROSeen with "n↦") as "#n⊒".
      iModIntro. iExists _. iFrame "n↦ n⊒". }
    iDestruct (view_at_elim with "⊒Vi n⊒@Vi") as "n⊒".

    (* 3. Create a boolean ghost resource *)
    iMod (ghost_var_alloc false) as (γb) "[Hγb Hγb']".

    (* 4. Apply `RcuDomain_register` rule to register these nodes into RCU system *)
    iAssert (|={⊤}=> @{Vi} (∃ ar,
      rcu.(traversal_spec.RcuBlockInfo) γd r ar (root_rtype r n γr γb ti Vi) ∗
      rcu.(traversal_spec.RcuPointsTo) γd ar [] ∗
      rcu.(traversal_spec.RcuPointedBy) γd ar ∅))%I with "[†r r↦ Hγb']" as ">H".
    { iCombine "†r Hγb' HINV" as "RES".
      iDestruct (view_at_objective_iff _ Vi with "RES") as "RES".
      iCombine "r↦ Dom@Vi RES" as "RES".
      rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].

      iIntros "(r↦ & #Dom & (†r & Hγb' & #HINV))".
      iMod (rcu.(traversal_spec.RcuDomain_register) (root_rtype r n γr γb ti Vi) ∅ (λ _, emp)%I _ _ ∅
        with "Dom †r [r↦ Hγb']") as "H". 1-3: solve_ndisj.
      { iIntros (a) "_". iModIntro. iSplitL; [|done].
        repeat iExists _. iFrame "r↦ HINV". iSplitR.
        - iPureIntro. rewrite lookup_singleton. split; [done|].
          rewrite dom_singleton_L. set_solver-.
        - rewrite lookup_singleton_ne; [|lia]. iFrame "Hγb'". }
      iDestruct "H" as (ar) "(_ & #BIr & Har↦ & Har← & _)".

      iModIntro. iExists ar. iFrame "BIr Har↦ Har←". }
    iDestruct "H" as (ar) "(#BIr@Vi & Har↦ & Har←)".
    iDestruct (view_at_elim with "⊒Vi BIr@Vi") as "BIr".

    iAssert (|={⊤}=> @{Vi} (∃ an,
      rcu.(traversal_spec.RcuBlockInfo) γd n an (node_rtype γn) ∗
      rcu.(traversal_spec.RcuPointsTo) γd an [] ∗
      rcu.(traversal_spec.RcuPointedBy) γd an ∅))%I with "[†n n↦]" as ">H".
    { iDestruct (view_at_objective_iff _ Vi with "†n") as "†n".
      iCombine "n↦ Dom@Vi †n" as "RES".
      rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].

      iIntros "(n↦ & #Dom & †n)".
      iMod (rcu.(traversal_spec.RcuDomain_register) (node_rtype γn) ∅ (λ _, emp)%I _ _ ∅
        with "Dom †n [n↦]") as "H". 1-3: solve_ndisj.
      { iIntros (a) "_". iModIntro. iSplitL; [|done]. iFrame "n↦". }
      iDestruct "H" as (an) "(_ & #BIn & Han↦ & Han← & _)".

      iModIntro. iExists an. iFrame "BIn Han↦ Han←". }
    iDestruct "H" as (an) "(#BIn@Vi & Han↦ & Han←)".
    iEval (rewrite view_at_objective_iff) in "Han↦".
    iDestruct (view_at_elim with "⊒Vi BIn@Vi") as "BIn".

    (* 5. Apply `RcuPointsTo_link` rule to register the
       initial incoming edge from the root to the node `n` *)
    iAssert (|==> @{Vi} (rcu.(traversal_spec.RcuPointsTo) γd ar [Some an] ∗
      rcu.(traversal_spec.RcuPointedBy) γd an {[(ar, 0)]}))%I
      with "[Har↦ Han←]" as ">[Har↦ Han←]".
    { iCombine "Har↦ Han←" as "RES".
      rewrite -view_at_bupd. iApply (view_at_mono with "RES"); [done|].

      iIntros "[Har↦ Han←]".
      iMod (rcu.(traversal_spec.RcuPointsTo_link) with "Har↦ Han←") as "[Har↦ Han←]".
      iSimpl in "Har↦".
      iEval (rewrite union_empty_l_L /=) in "Han←".

      iModIntro. iFrame "Har↦ Han←". }
    iEval (rewrite view_at_objective_iff) in "Har↦".
    iDestruct (rcu.(traversal_spec.RcuPointsToSnap_get) 0 with "Har↦") as "#ar↦an"; [done|].

    (* Allocate an invariant *)
    iMod (inv_alloc invN _ (clientInv γd γb ar an Vi) with "[-HΦ]") as "#Inv".
    { iNext. repeat iExists _. iFrame "Har↦ Har← Hγb Han←". done. }

    (* Now execute `Fork` and create a new thread.
       Two threads will execute the same `remove_node` by applying our lemma `remove_node_spec` *)
    iModIntro. wp_apply (wp_fork with "[]"); [solve_ndisj|..].
    - iNext. iIntros (tid').
      wp_apply remove_node_spec; [|done].
      (* Now prove the precondition of `remove_node_spec` *)
      iSplitR; [iFrame "Inv"|].
      iSplitR; [iFrame "⊒Vi"|].
      iSplitR; [iFrame "Dom"|].
      iSplitR; [iFrame "BIr"|].
      iSplitR; [iFrame "BIn"|].
      iFrame "ar↦an r⊒ n⊒".
    - iIntros "_". wp_seq.
      wp_apply remove_node_spec; [|done].
      (* Now prove the precondition of `remove_node_spec` *)
      iSplitR; [iFrame "Inv"|].
      iSplitR; [iFrame "⊒Vi"|].
      iSplitR; [iFrame "Dom"|].
      iSplitR; [iFrame "BIr"|].
      iSplitR; [iFrame "BIn"|].
      iFrame "ar↦an r⊒ n⊒".
  Qed.

End Client.
