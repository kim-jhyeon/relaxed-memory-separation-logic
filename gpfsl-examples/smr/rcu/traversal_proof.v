From iris.algebra Require Import auth gset.
From iris.base_logic.lib Require Import invariants ghost_map ghost_var.
From iris.proofmode Require Import tactics.
From gpfsl Require Import proofmode notation.
From gpfsl.examples.smr.helpers Require Import map set encode.
From gpfsl.examples.smr.logic Require Import node_link_history.
From gpfsl.examples.smr.rcu Require Import code base_spec traversal_spec.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples Require Import uniq_token.
From iris.prelude Require Import prelude.
From gpfsl.logic Require Import logatom atomics invariants.

Set Printing Projections.

Class rcu_traversalG Σ := RCUTraversalG {
  #[local] rcu_traversal_nlhG :: node_link_historyG Σ;
  #[local] rcu_traversal_D_agreeG :: inG Σ (agreeR (gsetO positive));
}.

Definition rcu_traversalΣ : gFunctors := #[
  node_link_historyΣ;
  GFunctor (agreeR (gsetO positive))
].

Global Instance subG_rcu_traversalΣ Σ :
  subG rcu_traversalΣ Σ → rcu_traversalG Σ.
Proof. solve_inG. Qed.

Section traversal_proof.
Context `{!noprolG Σ, !atomicG Σ, !rcu_traversalG Σ}.
Notation vProp := (vProp Σ).
Notation iProp := (iProp Σ).
Local Open Scope nat_scope.

Definition baseN (N : namespace) := N .@ "base".
Definition lhistN (N : namespace) := N .@ "lhist".
Definition tinvN (N : namespace) := N .@ "inv".

Context (N : namespace) (DISJN : N ## histN).
Context (base : rcu_base_spec Σ (baseN N)).

Implicit Types
  (γd γh γm γb γg γgb γgd γn γu γe : gname)
  (R D : gset aid)
  (lV : lhview)
  (GM : gmap aid (gname * gname))
  (Ha : list (option aid))
  (B L : gset (aid * nat))
  (EL : gmap aid nat)
  .

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

(* Most of the invariants and the proofs are defined/proven in `gpfsl-examples/smr/logic/node_link_history.v`,
   which develops a theory of link invariants for partially ordered writes.
   In particular, exact meaning of the following predicates are explained there:
   - HistAuth
   - HistNodeType
   - HistPointsTo
   - HistPointsToSnap
   - SeenDetached
   - DetachPerm
  *)

(* Collection of `RetiredInfo` resources in the base specification *)
Definition AllRetiredInfo γb γh R : vProp :=
  [∗ set] a ∈ R,
    (* - The retirer of the node `a` should observe that `a` has been detached
       - This implies that all threads that observed the retirement of `a` should
         be able to get the observation of detachment of `a` by
         `SeenRetired_RetiredInfo` rule ind the base specification *)
    base.(RetiredInfo) γb a (∃ D lV, SeenDetached γh D lV ∗ ⌜ a ∈ D ⌝)%I.

(* Main invariant of RCU traversal specification *)
Definition RcuDomainInternal γb γh : vProp :=
  ∃ R N,
    base.(base_spec.RcuAuth) γb R ∗
    HistAuth γh N ∗
    AllRetiredInfo γb γh R.

(* Definition of `RcuDomain` of RCU traversal specification *)
Definition RcuDomain γd d : vProp :=
  ∃ γb γh,
    ⌜ γd = encode (γb, γh) ⌝ ∗
    base.(base_spec.RcuDomain) γb d ∗
    inv (tinvN N) (RcuDomainInternal γb γh).

(* Definition of `Inactive` of RCU traversal specification *)
Definition Inactive γd g : vProp :=
  ∃ γb γh,
    ⌜ γd = encode (γb, γh) ⌝ ∗
    base.(base_spec.BaseInactive) γb g.

(* Definition of `Guard` of RCU traversal specification *)
Definition Guard γd γg g lV : vProp :=
  ∃ γb γh γgb γgd rV G D,
    ⌜ γd = encode (γb, γh) ∧ γg = encode (γgb, γgd) ⌝ ∗
    base.(base_spec.BaseGuard) γb γgb g rV G ∗
    (* Guard observes
       1. detachment of allocation IDs in `D`
       2. link view `lV` *)
    SeenDetached γh D lV ∗
    ⎡ own γgd (to_agree D) ⎤ ∗
    ⌜ rV ⊆ D ⌝.

Program Definition rcutype_to_hist_type rty a : hist_type Σ := {|
  hty_linked := rty.(rty_linked) a;
|}.

(* Definition of `RcuBlockInfo` of RCU traversal specification *)
Definition RcuBlockInfo γd l a rty : vProp :=
  ∃ γb γh,
    ⌜ γd = encode (γb, γh) ⌝ ∗
    base.(BlockInfo) γb l a rty.(rty_ty) ∗
    HistNodeType (lhistN N) γh a (rcutype_to_hist_type rty a).

(* Definition of `GuardedBlockInfo` of RCU traversal specification *)
Definition GuardedBlockInfo γd γg l a rty : vProp :=
  ∃ γb γh γgb γgd D,
    ⌜ γd = encode (γb, γh) ∧ γg = encode (γgb, γgd) ⌝ ∗
    base.(BaseGuardedBlockInfo) γb γgb l a rty.(rty_ty) ∗
    ⎡ own γgd (to_agree D) ⎤ ∗
    ⌜ a ∉ D ⌝.

(* Definition of `RcuPointsTo` of RCU traversal specification *)
Definition RcuPointsTo γd a Ha : vProp :=
  ∃ γb γh,
    ⌜ γd = encode (γb, γh) ⌝ ∗
    HistPointsTo γh a Ha.

(* Definition of `RcuPointsToSnap` of RCU traversal specification *)
Definition RcuPointsToSnap γd a n (next : option aid) : vProp :=
  ∃ γb γh,
    ⌜ γd = encode (γb, γh) ⌝ ∗
    HistPointsToSnap γh a n next.

(* Definition of `RcuPointedBy` of RCU traversal specification *)
Definition RcuPointedBy γd a B : vProp :=
  ∃ γb γh,
    ⌜ γd = encode (γb, γh) ⌝ ∗
    DetachPerm γh a B ∗
    base.(base_spec.RetirePerm) γb a.

(* Definition of `RetirePerm` of RCU traversal specification *)
Definition RetirePerm γd a : vProp :=
  ∃ γb γh D lV,
    ⌜ γd = encode (γb, γh) ⌝ ∗
    base.(base_spec.RetirePerm) γb a ∗
    (* Observes the detachment of a node with allocation ID `a` *)
    SeenDetached γh D lV ∗ ⌜ a ∈ D ⌝.

(* Proof of basic properties of Iris resources (persistency, timelessness, and objectiveness) *)
Global Instance RcuDomain_persistent γd d : Persistent (RcuDomain γd d) := _.
Global Instance RcuBlockInfo_persistent γd l a ty : Persistent (RcuBlockInfo γd l a ty) := _.
Global Instance RetirePerm_timeless γd a : Timeless (RetirePerm γd a) := _.
Global Instance GuardedBlockInfo_persistent γd γg l a ty : Persistent (GuardedBlockInfo γd γg l a ty) := _.
Global Instance RcuPointsTo_objective γd a Ha : Objective (RcuPointsTo γd a Ha) := _.
Global Instance RcuPointsTo_timeless γd a Ha : Timeless (RcuPointsTo γd a Ha) := _.
Global Instance RcuPointsToSnap_persistent γd a n next : Persistent (RcuPointsToSnap γd a n next) := _.
Global Instance RcuPointsToSnap_objective γd a n next : Objective (RcuPointsToSnap γd a n next) := _.
Global Instance RcuPointsToSnap_timeless γd a n next : Timeless (RcuPointsToSnap γd a n next) := _.
Global Instance RcuPointedBy_timeless γd a B : Timeless (RcuPointedBy γd a B) := _.

Lemma last_lookup' `{A : Type} (l : list A) :
  last l = l !! (length l - 1).
Proof. rewrite last_lookup. replace (Init.Nat.pred (length l)) with (length l - 1) by lia. done. Qed.

Lemma rcu_domain_new_spec :
  rcu_domain_new_spec' N base.(rcu_domain_new) RcuDomain.
Proof.
  rewrite /rcu_domain_new_spec'. intros. iIntros "_ HΦ". wp_apply wp_fupd.

  wp_apply (base.(base_spec.rcu_domain_new_spec) with "[//]").
  iIntros (γb d) "[#bD Hγb●]".

  (* Allocate ghost resources *)
  iMod HistAuth_alloc as (γh) "Hγh●".
  remember (encode (γb, γh)) as γd eqn:Hγd.

  (* Allocate an invariant *)
  iMod (inv_alloc (tinvN N) _ (RcuDomainInternal γb γh) with "[Hγb● Hγh●]") as "#Inv".
  { iNext. iFrame. iApply big_sepS_empty. done. }

  iModIntro. iApply ("HΦ" $! γd d).
  repeat iExists _. iFrame "bD Inv". done.
Qed.

Lemma RcuDomain_register :
  RcuDomain_register' N RcuDomain RcuBlockInfo RcuPointsTo RcuPointedBy.
Proof.
  rewrite /RcuDomain_register'. intros. rename H into DISJE'.
  rename H0 into SubN. rename H1 into SubE'E.
  iIntros "#D †l Res".
  iDestruct "D" as (??) "(%Hγd & bD & Inv)".

  (* Inv access *)
  iInv "Inv" as ">H" "Inv_close".
  iDestruct "H" as (R1 N1) "(Hγb●1 & Hγh●1 & #ARI1)".

  iMod (base.(base_spec.RcuDomain_register) _ (A ∪ N1) Rest _ _ E' with "bD Hγb●1 †l [Res]") as "H".
  { solve_ndisj. } { solve_ndisj. } { solve_ndisj. }
  { iIntros (a aNIN). iApply "Res". iPureIntro. set_solver. }
  iDestruct "H" as (a) "(%aNIN & Hγb●1 & #bBI & Perm & Rest)".

  iMod (HistAuth_new_node (lhistN N) _ _ a (rcutype_to_hist_type rty a) with "Hγh●1") as "H"; [set_solver|].
  iDestruct "H" as "(Hγh●1 & #a✓γh & a↦h & DPa)".

  (* Close the invariant *)
  iMod ("Inv_close" with "[Hγb●1 Hγh●1]") as "_".
  { iFrame. iFrame "ARI1". }

  iModIntro. iExists a. iSplitR; [iPureIntro; set_solver|]. iFrame "Rest".
  iSplitR; last iSplitL "a↦h".
  - repeat iExists _. iFrame "bBI a✓γh". done.
  - repeat iExists _. iFrame "a↦h". done.
  - repeat iExists _. iFrame. done.
Qed.

Lemma guard_new_spec :
  guard_new_spec' N base.(guard_new) RcuDomain Inactive.
Proof.
  rewrite /guard_new_spec'. intros.
  iIntros "#D" (Φ) "!> _ HΦ".
  iDestruct "D" as (??) "(%Hγd & bD & Inv)".

  wp_apply (base.(base_spec.guard_new_spec) with "bD [//]").
  iIntros (g) "bG". iApply "HΦ".
  repeat iExists _. iFrame. done.
Qed.

Lemma guard_activate_spec :
  guard_activate_spec' N base.(guard_activate) RcuDomain Inactive Guard.
Proof.
  rewrite /guard_activate_spec'. intros.
  iIntros "#D" (Φ) "!> G HΦ". wp_apply wp_fupd.

  iDestruct "D" as (??) "(%Hγd & bD & Inv)".
  iDestruct "G" as (??) "[%Hγd' bG]".
  encode_agree Hγd.

  wp_apply (base.(base_spec.guard_activate_spec) with "[$bG]").
  iIntros (γgb rV) "bG".

  (* Inv access *)
  iInv "Inv" as ">H" "Inv_close".
  iDestruct "H" as (R1 N1) "(Hγb●1 & Hγh●1 & #ARI1)".
  iMod (base.(rcu_auth_guard_subset) with "Hγb●1 bG") as "(Hγb●1 & bG & %SubrVR1)"; [solve_ndisj|].

  (* Get `SeenDetached` resource from the base spec's guard observation and `RetiredInfo` resources  *)
  iAssert ([∗ set] a ∈ rV, ∃ D lV, SeenDetached γh D lV ∗ ⌜ a ∈ D ⌝)%I with "[-]" as "#⊒D".
  { iApply big_sepS_forall. iIntros (a aIN).
    iDestruct (base.(Guard_seen_retired) with "bG") as "Seen"; [exact aIN|].
    iDestruct (big_sepS_elem_of _ _ a with "ARI1") as "Info"; [set_solver|].
    iDestruct (base.(SeenRetired_RetiredInfo) with "Seen Info") as "$". }
  iAssert (∃ D lV, SeenDetached γh D lV ∗ ⌜ rV ⊆ D ⌝)%I with "[]" as "H".
  { iInduction rV as [|a rV] "IH" using set_ind_L.
    { iExists ∅,∅. iSplitL; [|done]. iApply SeenDetached_empty. }

    iDestruct (big_sepS_insert with "⊒D") as "[H ⊒D']"; [set_solver|].
    iDestruct ("IH" with "[] ⊒D'") as "H'"; [iPureIntro; set_solver|].

    iDestruct "H'" as (??) "[SD %SubrVD]".
    iDestruct "H" as (D' lV') "[SD' %SubaD']".
    iDestruct (SeenDetached_union with "SD SD'") as (lV'') "[SD'' _]".
    repeat iExists _. iFrame "SD''". iPureIntro. set_solver. }

  iDestruct "H" as (D lV) "[SD %SubrVD]".
  iMod (own_alloc (to_agree D)) as (γgd) "#Hγgd"; [done|].
  remember (encode (γgb, γgd)) as γg eqn:Hγg.

  (* Close the invariant *)
  iMod ("Inv_close" with "[Hγb●1 Hγh●1]") as "_".
  { repeat iExists _. iFrame "Hγb●1 Hγh●1 ARI1". }

  iModIntro. iApply ("HΦ" $! γg lV).
  repeat iExists _. iFrame "bG SD Hγgd". iPureIntro. split_and!; try done.
Qed.

Lemma Guard_protect_RcuPointedBy :
  Guard_protect_RcuPointedBy' N RcuDomain RcuBlockInfo Guard GuardedBlockInfo RcuPointedBy.
Proof.
  rewrite /Guard_protect_RcuPointedBy'. intros. rename H into SubN.
  iIntros "#D G #BI a←".

  iDestruct "D" as (??) "(%Hγd & bD & Inv)".
  iDestruct "G" as (???????) "([%Hγd' %Hγg] & bG & #SD & #Hγgd & %SubrVD)".
  encode_agree Hγd.

  iAssert (⌜ a ∉ D ⌝)%I with "[-]" as %aNIND.
  { iIntros (aIN).
    iDestruct "a←" as (??) "(%Hγd' & Perm & _)".
    encode_agree Hγd.

    iDestruct (view_at_intro with "SD") as (V') "[_ SD']".
    iAssert (@{V ⊔ V'} False)%I with "[Perm]" as %?; [|done].
    iDestruct (view_at_mono_2 _ (V ⊔ V') with "Perm") as "Perm"; [solve_lat|].
    iDestruct (view_at_mono_2 _ (V ⊔ V') with "SD'") as "SD''"; [solve_lat|].
    iCombine "Perm SD''" as "RES".
    iApply (view_at_mono with "RES"); [done|].
    iIntros "[Perm SD]".
    by iDestruct (DetachPerm_SeenDetached_contra with "Perm SD") as %?. }

  iDestruct "BI" as (??) "(%Hγd' & bBI & a✓γh)".
  encode_agree Hγd.
  iMod (base.(Guard_protected) with "bG bBI") as "H".
  { solve_ndisj. } { set_solver. }
  iDestruct "H" as "(bG & #bGBI & _)".

  iModIntro. iFrame "a←". iSplitL.
  - repeat iExists _. iFrame "bG SD Hγgd". iPureIntro. done.
  - repeat iExists _. iFrame "bGBI Hγgd". iPureIntro. split_and!; try done.
Qed.

Lemma Guard_seen_linked :
  Guard_seen_linked' N RcuBlockInfo Guard.
Proof.
  rewrite /Guard_seen_linked'. intros. rename H into lVa.
  iIntros "G #BI".

  iDestruct "G" as (???????) "([%Hγd %Hγg] & bG & #SD & #Hγgd & %SubrVD)".
  iDestruct "BI" as (??) "(%Hγd' & bBI & a✓γh)".
  encode_agree Hγd.
  iEval (rewrite view_at_objective_iff) in "a✓γh".

  iMod (SeenDetached_get_obs with "SD a✓γh") as "$"; [solve_ndisj|done|].
  iModIntro. repeat iExists _. iFrame "bG SD Hγgd". done.
Qed.

Lemma RcuPointsToSnap_get :
  RcuPointsToSnap_get' N RcuPointsTo RcuPointsToSnap.
Proof.
  rewrite /RcuPointsToSnap_get'. intros. rename H into Hai.
  iDestruct 1 as (??) "[%Hγd a↦h]".
  iDestruct (HistPointsToSnap_get with "a↦h") as "#Snap"; [done|].
  repeat iExists _. iFrame "Snap". done.
Qed.

Lemma Guard_protect_RcuPointsTo :
  Guard_protect_RcuPointsTo' N RcuDomain RcuBlockInfo Guard GuardedBlockInfo RcuPointsToSnap.
Proof.
  rewrite /Guard_protect_RcuPointsTo'. intros. rename H into SubN. rename H0 into LE.
  iIntros "#D G #GBIa1 #a1↦@i #BIa2".

  iDestruct "D" as (??) "(%Hγd & bD & Inv)".
  iDestruct "G" as (???????) "([%Hγd' %Hγg] & bG & #SD & #Hγgd & %SubrVD)".
  encode_agree Hγd.

  iDestruct "a1↦@i" as (??) "[%Hγd' a1↦h@i]".
  encode_agree Hγd.

  iDestruct "GBIa1" as (?????) "([%Hγd' %Hγg'] & bGBIa1 & Hγgd' & %a1NIND)".
  encode_agree Hγd. encode_agree Hγg.
  iCombine "Hγgd Hγgd'" gives %<-%to_agree_op_inv_L. iClear "Hγgd'".

  iDestruct "BIa2" as (??) "(%Hγd' & bBIa2 & a2✓γh)".
  encode_agree Hγd.

  iDestruct (hist_optimistic_traversal with "SD a1↦h@i") as %a2NIND; [done..|].
  iMod (base.(Guard_protected) with "bG bBIa2") as "(bG & #bGBIa2 & _)".
  { solve_ndisj. } { set_solver. }

  iModIntro. iSplitL.
  - repeat iExists _. iFrame "bG SD Hγgd". iPureIntro. done.
  - repeat iExists _. iFrame "bGBIa2 Hγgd". iPureIntro. split_and!; try done.
Qed.

Lemma Guard_acc :
  Guard_acc' N Guard GuardedBlockInfo.
Proof.
  rewrite /Guard_acc'. intros. rename H into SubN.
  iIntros "#GBI G".
  iDestruct "G" as (???????) "([%Hγd %Hγg] & bG & #SD & #Hγgd & %SubrVD)".
  iDestruct "GBI" as (?????) "([%Hγd' %Hγg'] & bGBI & Hγgd' & %aNIND)".
  encode_agree Hγd. encode_agree Hγg.
  iCombine "Hγgd Hγgd'" gives %<-%to_agree_op_inv_L. iClear "Hγgd'".

  iMod (base.(base_spec.Guard_acc) with "bGBI bG") as "H"; [solve_ndisj|].
  iApply fupd_mask_intro; [solve_ndisj|]. iIntros "MaskChange".
  iDestruct "H" as (?) "[Res Return]". iFrame "Res".
  iMod "MaskChange" as "_".
  iIntros "Res". iMod ("Return" with "Res") as "bG".

  iModIntro. repeat iExists _. iFrame "bG SD Hγgd". iPureIntro. done.
Qed.

Lemma guard_deactivate_spec :
  guard_deactivate_spec' N base.(guard_deactivate) RcuDomain Inactive Guard.
Proof.
  rewrite /guard_deactivate_spec'. intros.
  iIntros "#D" (Φ) "!> G HΦ".
  iDestruct "D" as (??) "(%Hγd & bD & Inv)".
  iDestruct "G" as (???????) "([%Hγd' %Hγg] & bG & #SD & #Hγgd & %SubrVD)".
  encode_agree Hγd.

  wp_apply (base.(base_spec.guard_deactivate_spec) with "bG").
  iIntros "bG". iApply "HΦ".
  repeat iExists _. iFrame "bG". iPureIntro. done.
Qed.

Lemma guard_drop_spec :
  guard_drop_spec' N base.(guard_drop) RcuDomain Guard.
Proof.
  rewrite /guard_drop_spec'. intros.
  iIntros "#D" (Φ) "!> G HΦ".
  iDestruct "D" as (??) "(%Hγd & bD & Inv)".
  iDestruct "G" as (???????) "([%Hγd' %Hγg] & bG & #SD & #Hγgd & %SubrVD)".
  encode_agree Hγd.

  wp_apply (base.(base_spec.guard_drop_spec) with "bG"). done.
Qed.

Lemma guard_drop_inactive_spec :
  guard_drop_inactive_spec' N base.(guard_drop) RcuDomain Inactive.
Proof.
  rewrite /guard_drop_inactive_spec'. intros.
  iIntros "#D" (Φ) "!> G HΦ".
  iDestruct "D" as (??) "(%Hγd & bD & Inv)".
  iDestruct "G" as (??) "[%Hγd' bG]".
  encode_agree Hγd.

  wp_apply (base.(base_spec.guard_drop_inactive_spec) with "bG"). done.
Qed.

Lemma RetirePerm_Guard_agree :
  RetirePerm_Guard_agree' N RcuBlockInfo RetirePerm Guard GuardedBlockInfo.
Proof.
  rewrite /RetirePerm_Guard_agree'. intros.
  iIntros "Perm #BI1 G #GBI2".

  iDestruct "G" as (???????) "([%Hγd %Hγg] & bG & #SD & #Hγgd & %SubrVD)".
  iDestruct "Perm" as (????) "(%Hγd' & Perm & _)".
  encode_agree Hγd.
  iDestruct "BI1" as (??) "(%Hγd' & bBI1 & _)".
  encode_agree Hγd.
  iDestruct "GBI2" as (?????) "([%Hγd' %Hγg'] & bGBI2 & _)".
  encode_agree Hγd. encode_agree Hγg.

  by iDestruct (base.(Guard_RetirePerm_agree) with "bGBI2 bG bBI1 Perm") as %EQ.
Qed.

Lemma GuardedBlockInfo_agree :
  GuardedBlockInfo_agree' N GuardedBlockInfo.
Proof.
  rewrite /GuardedBlockInfo_agree'. intros.
  iIntros "#GBI1 #GBI2".

  iDestruct "GBI1" as (?????) "([%Hγd %Hγg] & bGBI1 & _)".
  iDestruct "GBI2" as (?????) "([%Hγd' %Hγg'] & bGBI2 & _)".
  encode_agree Hγd. encode_agree Hγg.

  by iDestruct (base.(base_spec.GuardedBlockInfo_agree) with "bGBI1 bGBI2") as %<-.
Qed.

Lemma RcuPointsTo_link :
  RcuPointsTo_link' N RcuPointsTo RcuPointedBy.
Proof.
  rewrite /RcuPointsTo_link'. intros.
  iIntros "a1↦ a2←".

  iDestruct "a1↦" as (??) "[%Hγd a1↦h]".
  iDestruct "a2←" as (??) "(%Hγd' & DPa2 & RPa2)".
  encode_agree Hγd.

  iMod (HistPointsTo_new_link_Some with "a1↦h DPa2") as "(a1↦h & DPa2 & %a1NINL2)".
  iModIntro. iSplitL "a1↦h".
  - repeat iExists _. iFrame. done.
  - repeat iExists _. iFrame. done.
Qed.

Lemma RcuPointsTo_unlink :
  RcuPointsTo_unlink' N RcuBlockInfo RcuPointsTo RcuPointedBy.
Proof.
  rewrite /RcuPointsTo_unlink'. intros. rename H into SubN. rename H0 into LASTHa1.
  have NZHa1 : length Ha1 ≠ 0 by destruct Ha1; try done; simpl; lia.
  iIntros "#BI a1↦ a2← #linked".

  iDestruct "a1↦" as (??) "[%Hγd a1↦h]".
  iDestruct "a2←" as (??) "(%Hγd' & DPa2 & RPa2)".
  encode_agree Hγd.

  iDestruct "BI" as (??) "(%Hγd' & bBI & a1✓γh)".
  encode_agree Hγd.
  iEval (rewrite view_at_objective_iff) in "a1✓γh".

  iMod (HistPointsTo_new_link_None with "a1↦h") as "a1↦h".
  iMod (DetachPerm_remove_by_seen_next _ _ _ (length Ha1 - 1)
    with "DPa2 a1✓γh linked") as "DPa2"; [solve_ndisj|lia|].

  iModIntro. iSplitL "a1↦h".
  - repeat iExists _. iFrame. done.
  - repeat iExists _. iFrame. done.
Qed.

Lemma RcuPointsTo_update :
  RcuPointsTo_update' N RcuBlockInfo RcuPointsTo RcuPointedBy.
Proof.
  rewrite /RcuPointsTo_update'. intros. rename H into SubN. rename H0 into LASTHa1.
  have NZHa1 : length Ha1 ≠ 0 by destruct Ha1; try done; simpl; lia.
  iIntros "#BI a1↦ a2← a3← #linked".

  iDestruct "a1↦" as (??) "[%Hγd a1↦h]".
  iDestruct "a2←" as (??) "(%Hγd' & DPa2 & RPa2)".
  encode_agree Hγd.

  iDestruct "a3←" as (??) "(%Hγd' & DPa3 & RPa3)".
  encode_agree Hγd.

  iDestruct "BI" as (??) "(%Hγd' & bBI & a1✓γh)".
  encode_agree Hγd.
  iEval (rewrite view_at_objective_iff) in "a1✓γh".

  iMod (HistPointsTo_new_link_Some with "a1↦h DPa3") as "(a1↦h & DPa3 & %a1NINL3)".
  iMod (DetachPerm_remove_by_seen_next _ _ _ (length Ha1 - 1)
    with "DPa2 a1✓γh linked") as "DPa2"; [solve_ndisj|lia|].

  iModIntro. iSplitL "a1↦h"; last iSplitL "DPa2 RPa2".
  - repeat iExists _. iFrame. done.
  - repeat iExists _. iFrame. done.
  - repeat iExists _. iFrame. done.
Qed.

Lemma RcuPointsTo_mark :
  RcuPointsTo_mark' N RcuBlockInfo RcuPointsTo RcuPointedBy.
Proof.
  rewrite /RcuPointsTo_mark'. intros. rename H into SubN. rename H0 into LASTHa1.
  have NZHa1 : length Ha1 ≠ 0 by destruct Ha1; try done; simpl; lia.
  iIntros "#BI a1↦ a2← #linked".

  iDestruct "a1↦" as (??) "[%Hγd a1↦h]".
  iDestruct "a2←" as (??) "(%Hγd' & DPa2 & RPa2)".
  encode_agree Hγd.

  iDestruct "BI" as (??) "(%Hγd' & bBI & a1✓γh)".
  encode_agree Hγd.
  iEval (rewrite view_at_objective_iff) in "a1✓γh".

  iMod (DetachPerm_remove_by_seen_next _ _ _ (length Ha1 - 1)
    with "DPa2 a1✓γh linked") as "DPa2"; [solve_ndisj|lia|].
  iMod (HistPointsTo_new_link_Some with "a1↦h DPa2") as "(a1↦h & DPa2 & %a1NINL2)".

  iModIntro. iSplitL "a1↦h".
  - repeat iExists _. iFrame. done.
  - repeat iExists _. iFrame. done.
Qed.

Lemma RcuPointedBy_detach :
  RcuPointedBy_detach' RetirePerm RcuPointedBy.
Proof.
  rewrite /RcuPointedBy_detach'. intros.
  iIntros "a←". iDestruct "a←" as (??) "(%Hγd & DPa & RPa)".
  iMod (node_detach with "DPa") as (D lV) "[#SD %aIND]".
  iModIntro. iFrame "RPa SD". iPureIntro. done.
Qed.

Lemma RcuPointedBy_clean :
  RcuPointedBy_clean' RetirePerm RcuPointedBy.
Proof.
  rewrite /RcuPointedBy_clean'. intros.
  iIntros "Perm a2←".

  iDestruct "a2←" as (??) "(%Hγd & DPa2 & RPa2)".
  iDestruct "Perm" as (????) "(%Hγd' & RPa1 & #SD & %a1IND)".
  encode_agree Hγd.

  iDestruct (DetachPerm_remove_by_seen_detach _ _ _ n with "DPa2 SD") as "DPa2"; [exact a1IND|].
  iSplitR "DPa2 RPa2".
  - repeat iExists _. iFrame "∗#". done.
  - repeat iExists _. iFrame "∗#". done.
Qed.

Lemma RcuPointedBy_seen_next :
  RcuPointedBy_seen_next' N RcuBlockInfo RcuPointedBy.
Proof.
  rewrite /RcuPointedBy_seen_next'. intros.
  iIntros "#BI a2← #linked".

  iDestruct "a2←" as (??) "(%Hγd & DPa2 & RPa2)".
  iDestruct "BI" as (??) "(%Hγd' & bBI & a1✓γh)".
  encode_agree Hγd.
  iEval (rewrite view_at_objective_iff) in "a1✓γh".
  iMod (DetachPerm_remove_by_seen_next _ _ _ n
    with "DPa2 a1✓γh linked") as "DPa2"; [solve_ndisj|lia|].

  iModIntro. repeat iExists _. iFrame. done.
Qed.

Lemma rcu_domain_retire_spec :
  rcu_domain_retire_spec' N base.(rcu_domain_retire) RcuDomain RcuBlockInfo RetirePerm.
Proof.
  rewrite /rcu_domain_retire_spec'. intros. subst sz.
  iIntros "#D #BI" (Φ) "!> Perm HΦ".

  iDestruct "D" as (??) "(%Hγd & bD & Inv)".
  iDestruct "BI" as (??) "(%Hγd' & bBI & _)".
  encode_agree Hγd.
  iDestruct "Perm" as (????) "(%Hγd' & Perm & #SD & %aIND)".
  encode_agree Hγd.

  awp_apply (base.(base_spec.rcu_domain_retire_spec)
    (∃ D lV, SeenDetached γh D lV ∗ ⌜ a ∈ D ⌝)%I with "bD bBI Perm [] HΦ").
  { done. } { iFrame "SD". done. }
  iInv "Inv" as ">H".
  iDestruct "H" as (R1 N1) "(Hγb●1 & Hγh●1 & #ARI1)".

  iAaccIntro with "Hγb●1".
  { iIntros "Hγb●1". iModIntro. iSplitL; [|done].
    repeat iExists _. iFrame. iFrame "ARI1". }

  iIntros "(Hγb●1 & #a✓γb & _)".

  (* Close the invariant *)
  iModIntro. iSplitL.
  { iNext. repeat iExists _. iFrame.
    destruct (decide (a ∈ R1)) as [aIN|aNIN].
    - rewrite (_: {[a]} ∪ R1 = R1); [|set_solver]. iFrame "ARI1".
    - iApply big_sepS_insert; [done|]. iFrame "ARI1 a✓γb". }

  iIntros "HΦ". iApply "HΦ". done.
Qed.

End traversal_proof.

From gpfsl.examples.smr.rcu Require Import base_proof.

(* Construct the `rcu_traversal_spec` record (defined in `gpfsl-examples/smr/rcu/traversal_spec.v`)
   which lists the collection of specifications that RCU traversal specificiation should satisfy.
   This ensures that we have fully verified the traversal specification. *)

Class rcu_traversal_fullG Σ := RCUTraversalFULLG {
  #[local] rcu_traversal_onlyG :: rcu_traversalG Σ;
  #[local] rcu_traversal_baseG :: rcu_fullG Σ;
}.

Definition rcu_traversal_fullΣ : gFunctors := #[
  rcu_traversalΣ;
  rcu_fullΣ
].

Global Instance subG_rcu_traversal_fullΣ Σ :
  subG rcu_traversal_fullΣ Σ → rcu_traversal_fullG Σ.
Proof. solve_inG. Qed.

Program Definition rcu_traversal_impl {N} `{!noprolG Σ, !atomicG Σ, !rcu_traversal_fullG Σ}
  (DISJ : N ## histN) (base := @rcu_impl (baseN N) Σ _ _ _ _)
  : rcu_traversal_spec Σ N := {|
    traversal_spec.rcu_spec_code := base.(base_spec.rcu_spec_code);

    traversal_spec.rcu_domain_new_spec := rcu_domain_new_spec N base;
    traversal_spec.RcuDomain_register := RcuDomain_register N DISJ base;
    traversal_spec.guard_new_spec := guard_new_spec N base;
    traversal_spec.guard_activate_spec := guard_activate_spec N DISJ base;
    traversal_spec.Guard_protect_RcuPointedBy := Guard_protect_RcuPointedBy N DISJ base;
    traversal_spec.Guard_seen_linked := Guard_seen_linked N base;
    traversal_spec.RcuPointsToSnap_get := RcuPointsToSnap_get N;
    traversal_spec.Guard_protect_RcuPointsTo := Guard_protect_RcuPointsTo N DISJ base;
    traversal_spec.Guard_acc := Guard_acc N base;
    traversal_spec.guard_deactivate_spec := guard_deactivate_spec N base;
    traversal_spec.guard_drop_spec := guard_drop_spec N base;
    traversal_spec.guard_drop_inactive_spec := guard_drop_inactive_spec N base;
    traversal_spec.RetirePerm_Guard_agree := RetirePerm_Guard_agree N base;
    traversal_spec.GuardedBlockInfo_agree := GuardedBlockInfo_agree N base;
    traversal_spec.RcuPointsTo_link := RcuPointsTo_link N base;
    traversal_spec.RcuPointsTo_unlink := RcuPointsTo_unlink N base;
    traversal_spec.RcuPointsTo_update := RcuPointsTo_update N base;
    traversal_spec.RcuPointsTo_mark := RcuPointsTo_mark N base;
    traversal_spec.RcuPointedBy_detach := RcuPointedBy_detach N base;
    traversal_spec.RcuPointedBy_clean := RcuPointedBy_clean N base;
    traversal_spec.RcuPointedBy_seen_next := RcuPointedBy_seen_next N base;
    traversal_spec.rcu_domain_retire_spec := rcu_domain_retire_spec N DISJ base;
  |}.
Next Obligation.
  intros. solve_ndisj.
Qed.
