From iris.proofmode Require Import proofmode monpred.
From iris.bi Require Import fractional monpred.
From iris.base_logic.lib Require Import ghost_map.

From gpfsl.algebra Require Import lattice_cmra.
From gpfsl.examples.smr.algebra Require Import coPneset coP_auth.
From gpfsl.examples.smr.logic Require Import coP_ghost_map.
From gpfsl.examples.smr.helpers Require Import encode.
From gpfsl.base_logic Require Import frame_instances.
From gpfsl.logic Require Export invariants.

Require Import iris.prelude.options.

(** * View-dependent cancellable invariant with decoupled access view registration. *)
(* This is a variant of cancellable invariants designed for RMC
   (paper: https://doi.org/10.1145/3371102, Rocq: `gpfsl/logic/view_invariants.v`).

   Key functionality of this invariant is the rule `dvcinv_cancel`,
   which allows us to cancel the invariant and take out the internal resource.

   Key predicates:

   - dvcinv γ N P
      This is the persistent invariant storing the protected resource `P`.

      Parameters:
      + γ: The unique identifier to this cancellable invariant
      + N: Namespace for this invariant to avoid reentrancy
      + P: The resource stored in the invariant

   - dvcinv_tok γ q
      This is a permission to access the cancellable invariant. It is
      fractional (`dvcinv_tok_fractional`), thus it can be freely distributed to
      all threads who want to access this invariant. When cancelling the
      invariant, the full ownership of `dvcinv_tok` is consumed in order to
      prevent any further access to the invariant.

      Parameters:
      + γ: The unique identifier to the cancellable invariant
      + q: The fraction of current ownership of this resource.
           0 < q ≤ 1 holds, and q=1 denotes the full ownership.

   - dvcinv_acc_auth γ E
      This resource tracks a collection `E` of all *invariant access events*.
      The observation of all events in `E` should be guaranteed in order to cancel
      the invariant.

      Parameters:
      + γ: The unique identifier to the cancellable invariant
      + E: A collection of all invariant access events

   - dvcinv_seen_acq γ E
      This resource asserts an observation of invariant access events.

      Parameters:
      + γ: The unique identifier to the cancellable invariant
      + E: A collection of observed invariant access events
*)

Class dvcinvG Σ := {
  #[local] dvcinv_stateG :: coP_ghost_mapG Σ () bool; (* actually ghost_vars work.. *)
  #[local] dvcinv_viewsG :: ghost_mapG Σ positive view;
}.
Definition dvcinvΣ : gFunctors :=
  #[ coP_ghost_mapΣ () bool; ghost_mapΣ positive view ].

Global Instance subG_dvcinvG Σ : subG dvcinvΣ Σ → dvcinvG Σ.
Proof. solve_inG. Qed.

Section defs.
Context `{invGS Σ, dvcinvG Σ}.
Local Notation vProp := (vProp Σ).
Implicit Types
  (γ γf γv : gname) (q : coPneset) (N : namespace)
  (P : vProp) (e : positive) (E : gset positive)
  (MV : gmap positive view)
  .

Local Definition dvcinv_int_invariant γ P : vProp :=
  ∃ γf γv (b : bool) MV,
    let V := map_fold (λ _ a b, a ⊔ b) ∅ MV in
    ⌜ γ = encode (γf, γv) ⌝ ∗
    ⎡ coP_ghost_map_auth γf 1 {[() := b]} ⎤ ∗
    ⎡ ghost_map_auth γv (1/2)%Qp MV ⎤ ∗

    (* `b` is a boolean flag that represents whether this invariant is cancelled or not *)
    match b with
    | true => @{V} P
    | false => emp
    end
  .

Definition dvcinv_def γ N P : vProp :=
  inv N (dvcinv_int_invariant γ P)%I.
Definition dvcinv_aux : seal (@dvcinv_def). Proof. by eexists. Qed.
Definition dvcinv := unseal (@dvcinv_aux).
Definition dvcinv_eq : @dvcinv = _ := seal_eq _.

Definition dvcinv_tok_def γ q : vProp :=
  ∃ γf γv,
    ⌜ γ = encode (γf, γv) ⌝ ∗
    (* Invariant is not cancelled yet *)
    ⎡ () ↪c[γf]{q} true ⎤.
Definition dvcinv_tok_aux : seal (@dvcinv_tok_def). Proof. by eexists. Qed.
Definition dvcinv_tok := unseal (@dvcinv_tok_aux).
Definition dvcinv_tok_eq : @dvcinv_tok = _ := seal_eq _.

Definition dvcinv_acc_auth_def γ E : vProp :=
  ∃ γf γv MV,
    ⌜ γ = encode (γf, γv) ⌝ ∗
    ⎡ ghost_map_auth γv (1/2)%Qp MV ⎤ ∗
    ⌜ E = dom MV ⌝.
Definition dvcinv_acc_auth_aux : seal (@dvcinv_acc_auth_def). Proof. by eexists. Qed.
Definition dvcinv_acc_auth := unseal (@dvcinv_acc_auth_aux).
Definition dvcinv_acc_auth_eq : @dvcinv_acc_auth = _ := seal_eq _.

Definition dvcinv_seen_acq_def γ E : vProp :=
  ∃ γf γv V,
    ⌜ γ = encode (γf, γv) ⌝ ∗ ⊒V ∗
    [∗ set] e ∈ E,
      ∃ V', ⎡ e ↪[γv]□ V' ⎤ ∗ ⌜ V' ⊑ V ⌝.
Definition dvcinv_seen_acq_aux : seal (@dvcinv_seen_acq_def). Proof. by eexists. Qed.
Definition dvcinv_seen_acq := unseal (@dvcinv_seen_acq_aux).
Definition dvcinv_seen_acq_eq : @dvcinv_seen_acq = _ := seal_eq _.

End defs.

Section proofs.
Context `{invGS Σ, dvcinvG Σ}.
Local Notation vProp := (vProp Σ).
Implicit Types
  (γ γf γv : gname) (q : coPneset) (N : namespace)
  (P : vProp) (e : positive) (E : gset positive)
  (MV : gmap positive view)
  .
Local Open Scope nat_scope.

Global Instance dvcinv_persistent γ N P : Persistent (dvcinv γ N P).
Proof. rewrite dvcinv_eq. apply _. Qed.
Global Instance dvcinv_tok_timeless γ q : Timeless (dvcinv_tok γ q).
Proof. rewrite dvcinv_tok_eq. apply _. Qed.
Global Instance dvcinv_tok_objective γ q : Objective (dvcinv_tok γ q).
Proof. rewrite dvcinv_tok_eq. apply _. Qed.
Global Instance dvcinv_acc_auth_timeless γ E : Timeless (dvcinv_acc_auth γ E).
Proof. rewrite dvcinv_acc_auth_eq. apply _. Qed.
Global Instance dvcinv_acc_auth_objective γ E : Objective (dvcinv_acc_auth γ E).
Proof. rewrite dvcinv_acc_auth_eq. apply _. Qed.
Global Instance dvcinv_seen_acq_timeless γ E : Timeless (dvcinv_seen_acq γ E).
Proof. rewrite dvcinv_seen_acq_eq. apply _. Qed.
Global Instance dvcinv_seen_acq_persistent γ E : Persistent (dvcinv_seen_acq γ E).
Proof. rewrite dvcinv_seen_acq_eq. apply _. Qed.

Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

(* The ownership of `dvcinv_tok` can be freely splitted/merged so that multiple
   threads can access the invariant using the token *)
Lemma dvcinv_tok_fractional γ q1 q2 :
  q1 ## q2 →
  dvcinv_tok γ (q1 ∪ q2) ⊣⊢ dvcinv_tok γ q1 ∗ dvcinv_tok γ q2.
Proof.
  iIntros (DISJ). rewrite dvcinv_tok_eq. iSplit.
  - iDestruct 1 as (??) "[%Hγ Hq1q2]".
    rewrite coP_ghost_map_elem_fractional; [|done].
    iDestruct "Hq1q2" as "[Hq1 Hq2]".
    iSplitL "Hq1"; iExists _,_; iFrame; done.
  - iIntros "[H1 H2]".
    iDestruct "H1" as (??) "[%Hγ Hq1]".
    iDestruct "H2" as (??) "[%Hγ' Hq2]".
    encode_agree Hγ.
    iCombine "Hq1 Hq2" as "Hq1q2".
    rewrite -coP_ghost_map_elem_fractional; [|done].
    iExists _,_. iFrame. done.
Qed.

(* `dvcinv_seen_acq` can be freely merged or splitted *)
Lemma dvcinv_seen_acq_join γ E1 E2 :
  dvcinv_seen_acq γ (E1 ∪ E2) ⊣⊢ dvcinv_seen_acq γ E1 ∗ dvcinv_seen_acq γ E2.
Proof.
  rewrite dvcinv_seen_acq_eq. iSplit.
  - iDestruct 1 as (???) "(%Hγ & #⊒V & #BIG)". iSplit.
    + repeat iExists _. iFrame "⊒V". iSplit; [done|].
      iApply big_sepS_forall. iIntros (e eIN).
      iDestruct (big_sepS_elem_of _ _ e with "BIG") as "H"; [set_solver +eIN|].
      iFrame "H".
    + repeat iExists _. iFrame "⊒V". iSplit; [done|].
      iApply big_sepS_forall. iIntros (e eIN).
      iDestruct (big_sepS_elem_of _ _ e with "BIG") as "H"; [set_solver +eIN|].
      iFrame "H".
  - iIntros "[H1 H2]".
    iDestruct "H1" as (?? V1) "(%Hγ & #⊒V1 & #BIG1)".
    iDestruct "H2" as (?? V2) "(%Hγ' & #⊒V2 & #BIG2)".
    encode_agree Hγ.

    iCombine "⊒V1 ⊒V2" as "⊒V".
    rewrite monPred_in_view_op.
    repeat iExists _. iFrame "⊒V". iSplit; [done|].
    iApply big_sepS_forall. iIntros (e eIN).
    rewrite elem_of_union in eIN. destruct eIN as [eIN|eIN].
    + iDestruct (big_sepS_elem_of with "BIG1") as "H"; [done|].
      iDestruct "H" as (?) "[Elem %Le]".
      iExists _. iFrame "Elem". iPureIntro. solve_lat.
    + iDestruct (big_sepS_elem_of with "BIG2") as "H"; [done|].
      iDestruct "H" as (?) "[Elem %Le]".
      iExists _. iFrame "Elem". iPureIntro. solve_lat.
Qed.

(* Allocate a new cancellable invariant *)
Lemma dvcinv_alloc N (Ec : coPset) :
  ⊢ |={Ec}=> ∃ γ, ∀ (P : vProp) (e_init : positive),
    ▷ P ={Ec}=∗
    dvcinv γ N P ∗ dvcinv_tok γ ⊤ ∗ dvcinv_acc_auth γ {[e_init]} ∗ dvcinv_seen_acq γ {[e_init]}.
Proof.
  iMod coP_ghost_map_alloc_empty as (γf) "Hγf●".
  iMod (coP_ghost_map_insert () true with "Hγf●") as "[Hγf● Hγf]"; [done|].
  rewrite (_: <[():=true]> ∅ = {[():=true]}); [|done].

  iMod ghost_map_alloc_empty as (γv) "Hγv●".
  remember (encode (γf, γv)) as γ eqn:Hγ.

  iModIntro. iExists γ. iIntros (P e_init) "P".
  iDestruct (view_at_intro with "P") as (V) "[#⊒V P@V]".
  iMod (ghost_map_insert_persist e_init V with "Hγv●") as "[[Hγv● Hγv●'] #e_init↪γv]"; [done|].

  iMod (inv_alloc N _ (dvcinv_int_invariant γ P) with "[P@V Hγf● Hγv●]") as "#I".
  { iNext. repeat iExists _. iFrame . iSplitR; [done|].
    rewrite map_fold_insert_L; last first.
    { rewrite -not_elem_of_dom. rewrite dom_empty_L. set_solver-. }
    { intros. clear. solve_lat. }
    rewrite map_fold_empty. iFrame. }

  iModIntro. rewrite dvcinv_eq dvcinv_tok_eq dvcinv_acc_auth_eq dvcinv_seen_acq_eq.
  iFrame "I". iSplitL "Hγf"; last iSplitL.
  - repeat iExists _. iFrame. done.
  - repeat iExists _. iFrame. iPureIntro; split; [done|].
    rewrite dom_insert_L dom_empty_L. set_solver-.
  - iExists _,_,V. iFrame "⊒V". iSplit; [done|].
    iApply big_sepS_singleton. iExists _. iFrame "e_init↪γv". done.
Qed.

(* Cancel the invariant and get the internal resource.
   To do this, this rule (1) consumes a full ownership of `dvcinv_tok` to
   prevent any future access to the invariant, and (2) requires full
   observation of all invariant access events *)
Lemma dvcinv_cancel γ N P E Ec :
  ↑N ⊆ Ec →
  dvcinv γ N P -∗
  dvcinv_tok γ ⊤ -∗
  dvcinv_acc_auth γ E -∗
  dvcinv_seen_acq γ E ={Ec}=∗
  ▷ P ∗ dvcinv_acc_auth γ E.
Proof.
  iIntros (SubN) "#I Htok Auth #Seen".
  rewrite dvcinv_eq dvcinv_tok_eq dvcinv_acc_auth_eq dvcinv_seen_acq_eq.

  iDestruct "Seen" as (???) "(%Hγ & #⊒V & BIG)".
  iDestruct "Htok" as (??) "[%Hγ' Elem]".
  encode_agree Hγ.
  iDestruct "Auth" as (???) "(%Hγ' & Hγv● & ->)".
  encode_agree Hγ.

  iInv "I" as "H" "Hclose".
  iDestruct "H" as (????) "(>%Hγ' & >Hγf● & >Hγv●' & P)".
  encode_agree Hγ.
  iDestruct (ghost_map_auth_agree with "Hγv● Hγv●'") as %<-.
  iDestruct (coP_ghost_map_lookup with "Hγf● Elem") as %EQb.
  rewrite lookup_singleton in EQb. inversion EQb. subst b. clear EQb.

  iAssert (⌜ ∀ e' V', MV !! e' = Some V' → V' ⊑ V ⌝)%I with "[-]" as %LeMVV.
  { iIntros (e' V' MVe').
    iDestruct (big_sepS_elem_of _ _ e' with "BIG") as "H"; [by rewrite elem_of_dom MVe'|].
    iDestruct "H" as (?) "[e'↪γv %Le]".
    iDestruct (ghost_map_lookup with "Hγv● e'↪γv") as %Hlookup.
    rewrite MVe' in Hlookup. inversion Hlookup. subst V'0. clear Hlookup. done. }

  have LeV : map_fold (λ _ a b, a ⊔ b) ∅ MV ⊑ V.
  { induction MV as [|e' V' MV MVe' IH] using map_ind.
    - rewrite map_fold_empty. done.
    - rewrite map_fold_insert_L; last first; [done|..].
      { intros. clear. solve_lat. }
      have ? : map_fold (λ _ a b, a ⊔ b) ∅ MV ⊑ V.
      { apply IH. intros e'' V'' MVe''. eapply (LeMVV e'').
        rewrite lookup_insert_ne; [done|].
        unfold not. intros. subst e''. rewrite MVe' in MVe''. done. }
      have ? : V' ⊑ V.
      { eapply (LeMVV e'). rewrite lookup_insert. done. }
      solve_lat. }

  iEval (rewrite -view_at_later) in "P".
  iDestruct (view_at_mono_2 _ V with "P") as "P"; [done|].
  iDestruct (view_at_elim with "⊒V P") as "P".

  iMod (coP_ghost_map_delete with "Hγf● Elem") as "Hγf●".
  iMod (coP_ghost_map_insert () false with "Hγf●") as "[Hγf● _]"; [by rewrite lookup_delete|].
  rewrite (_: <[():=false]> (delete () {[() := true]}) = {[() := false]}); [|done].

  iMod ("Hclose" with "[Hγf● Hγv●]") as "_".
  { repeat iExists _. iFrame. done. }

  iModIntro. iFrame "P".
  repeat iExists _. iFrame. iPureIntro. done.
Qed.

(* Access the invariant.
   This requires an ownership of `dvcinv_tok` to guarantee that it has not been
   cancelled yet. Also, this rule produces a new invariant access event. *)
Lemma dvcinv_acc γ N P q Ec :
  ↑N ⊆ Ec →
  dvcinv γ N P -∗
  dvcinv_tok γ q ={Ec,Ec∖↑N}=∗
  ∃ V, (⊔{V} ▷ P) ∗ dvcinv_tok γ q ∗
    (∀ E e, ⌜ e ∉ E ⌝ -∗ ⊔{V} ▷ P -∗ dvcinv_acc_auth γ E ={Ec∖↑N,Ec}=∗
        dvcinv_acc_auth γ (E ∪ {[e]}) ∗ dvcinv_seen_acq γ {[e]}).
Proof.
  iIntros (SubN) "#I Htok".
  rewrite dvcinv_eq dvcinv_tok_eq dvcinv_acc_auth_eq dvcinv_seen_acq_eq.

  iDestruct "Htok" as (??) "[%Hγ Elem]".
  iInv "I" as "H" "Hclose".
  iDestruct "H" as (????) "(>%Hγ' & >Hγf● & >Hγv● & P)".
  encode_agree Hγ.
  iDestruct (coP_ghost_map_lookup with "Hγf● Elem") as %EQb.
  rewrite lookup_singleton in EQb. inversion EQb. subst b. clear EQb.

  set Vb := map_fold (λ _ a b, a ⊔ b) ∅ MV.
  iEval (rewrite -view_at_later) in "P".

  iDestruct (view_at_intro emp%I with "[]") as (V) "[⊒V _]"; [done|].
  iDestruct (view_at_mono_2 _ (V ⊔ Vb) with "P") as "P"; [solve_lat|].
  iDestruct (view_join_intro_at with "P ⊒V") as "P".

  iModIntro. iFrame "P". iSplitL "Elem".
  { repeat iExists _. iFrame. done. }

  iIntros (??) "%eE P Auth".
  iDestruct "Auth" as (???) "(%Hγ' & Hγv●' & ->)".
  encode_agree Hγ.
  iDestruct (ghost_map_auth_agree with "Hγv● Hγv●'") as %<-.
  iCombine "Hγv● Hγv●'" as "Hγv●".

  iDestruct (view_join_elim' with "P ⊒V") as (V') "(#⊒V' & %LeVV' & P)".
  iMod (ghost_map_insert_persist e V' with "Hγv●") as "[[Hγv● Hγv●'] #e↪γv]".
  { rewrite -not_elem_of_dom. done. }

  iMod ("Hclose" with "[Hγf● Hγv● P]") as "_".
  { iNext. repeat iExists _. iFrame. iSplitR; [done|].
    rewrite map_fold_insert_L; last first.
    { rewrite -not_elem_of_dom. done. }
    { intros. clear. solve_lat. }
    iFrame "P". }

  iModIntro. iSplitL.
  - repeat iExists _. iFrame. iPureIntro. split; [done|].
    rewrite dom_insert_L. set_solver-.
  - iExists _,_,V'. iFrame "⊒V'". iSplitR; [done|].
    iApply big_sepS_singleton. iExists _. iFrame "e↪γv". done.
Qed.

End proofs.
