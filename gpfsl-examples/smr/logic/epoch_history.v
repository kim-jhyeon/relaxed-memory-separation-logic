From iris.algebra Require Import auth gset csum excl.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From iris.bi Require Import big_op.

From gpfsl Require Import proofmode notation.
From gpfsl.examples Require Import list_helper.
From gpfsl.examples.logic Require Import mono_list saved_vprop.
From gpfsl.examples.smr.helpers Require Import list encode.

From iris.prelude Require Import prelude.

(* This file develops a theory that abstracts the behavior of epoch-based RCU
   algorithm. We define the notion of *epoch history* which organizes a set of
   events by epoch numbers at which each event is occurred.

   | epoch | set of events |
   | ----- | ------------- |
   |   0   |  e1, e2       | ← set of events occurred at epoch 0 (finalized)
   |   1   |  e3, e4, e5   | ← set of events occurred at epoch 1 (finalized)
   |   2   |  e6, e7, e8   | ← set of events occurred at epoch 2
   |   3   |  e9, e10      | ← set of events occurred at epoch 3

   This idea is expressed as a type `list (gset positive)` (for `ehist` or
   `ehistF` variables) where an element at `i`th index is a set of events
   (identified by its ID with type `positive`) occurred at `i`th epoch.

   *Finalized* epochs are all epochs `e` with `e ≤ ge - 2` where `ge` is the
   latest epoch. In these epochs, we cannot insert a new event. This models the
   actual implementation of the epoch-based RCU algorithm where all threads in
   the critical region are at either epoch `ge - 1` or `ge` where `ge` is the
   current global epoch.

   Key predicates:

   - epoch_history_auth γ ehist
      This resource is an authoritative ownership of the epoch history `ehist`.

      Parameters:
      + γ: The unique identifier to this ghost resource
      + ehist: Epoch history

   - epoch_history_snap γ e Ie
      This is a persistent snapshot of the epoch history at specific epoch `e`.
      See `epoch_history_auth_snap` rule to see the relationship with `epoch_history_auth`.

      Parameters:
      + γ: The unique identifier to this ghost resource
      + Ie: Collection of events occurred at epoch `e`

   - epoch_history_finalized γ ehistF
      This is a persistent resource that asserts (1) `ehistF` is a sub-history
      of the entire epoch history that contains only finalized epochs, and (2)
      observation of all events in these finalized epochs.

      Parameters:
      + γ: The unique identifier to this ghost resource
      + ehistF: Epoch history containing only finalized epochs

   - epoch_history_guards γ e gcnt
      This resource asserts that there are `gcnt` number of guards in the epoch `e`.
      This is used to get a new guard (see `epoch_history_new_guard` rule).

      Parameters:
      + γ: The unique identifier to this ghost resource
      + e: Epoch number
      + gcnt: The number of guards in the epoch `e`

   - epoch_history_guard γ e idx
      This resource represents an `idx`th guard activated at the epoch `e`. It
      tracks the thread view of the owner thread that includes all events made by
      this guard, so the `epoch_history_register_event` rule that inserts a new
      event into the epoch `e` requires the guard resource.

      Parameters:
      + γ: The unique identifier to this ghost resource
      + e: Epoch number at which this guard is activated
      + idx: Index of the guard as the unique identifier

   - epoch_event_info γ i P
      This resource asserts that any thread who observed the event `i` can get
      the resource `P` (see `epoch_history_finalized_acc` rule). `P` should be
      persistent and hold at the thread view of the thread producing the event `i`
      (see `epoch_history_register_event` rule).

      Parameters:
      + γ: The unique identifier to this ghost resource
      + i: Unique identifier of this event
      + P: Arbitrary (persistent) resource
*)

Class epoch_historyG Σ := EpochHistoryG {
  #[local] epoch_gnamesG :: mono_listG (gname * gname) Σ;
  #[local] epoch_eventsG :: mono_listG (positive * view * gname) Σ;
  #[local] epoch_events_mapG :: ghost_mapG Σ positive (nat * nat);
  #[local] epoch_guardsG :: mono_listG gname Σ;
  #[local] epoch_guard_obsG :: mono_listG positive Σ;
  #[local] epoch_savedG :: savedvPropG Σ;
}.

Definition epoch_historyΣ : gFunctors :=
  #[mono_listΣ (gname * gname);
    mono_listΣ (positive * view * gname);
    ghost_mapΣ positive (nat * nat);
    mono_listΣ gname;
    mono_listΣ positive;
    savedvPropΣ].

Global Instance subG_epoch_historyΣ {Σ} :
  subG epoch_historyΣ Σ → epoch_historyG Σ.
Proof. solve_inG. Qed.

Section defs.
Context `{!epoch_historyG Σ}.
Implicit Types
  (γ γe γm γi γg γo γp : gname) (ehist ehistF : list (gset positive))
  (e : nat) (Ie : gset positive) (Le : list (positive * view * gname))
  (EL : list (gname * gname)) (GL : list gname) (OL : list positive)
  (ev : positive) (EM : gmap positive (nat * nat)).
Notation vProp := (vProp Σ).

Definition fold_hist ehist : gset positive := foldr (∪) ∅ ehist.

(* Each event is observed by the guard that generated the event *)
Definition observed_by_guard γg (E : list positive) : vProp :=
  [∗ list] ev ∈ E,
    ∃ gidx γo,
      ⎡ mono_list_idx_own γg gidx γo ⎤ ∗
      (∃ idx, ⎡ mono_list_idx_own γo idx ev ⎤).

(* Every event is unique, so we establish a mapping from
   event id -> (epoch number, index among events in the epoch) *)
Definition EventUniqMap γm (E : list positive) e : vProp :=
  [∗ list] idx↦ev ∈ E, ⎡ ev ↪[γm]□ (e, idx) ⎤.

Definition finalized_epochs_info γe γm ehistF : vProp :=
  [∗ list] e↦Ie ∈ ehistF,
    ∃ γi γg Le,
      ⎡ mono_list_idx_own γe e (γi, γg) ⎤ ∗
      ⎡ mono_list_auth_pown γi Le ⎤ ∗
      observed_by_guard γg Le.*1.*1 ∗
      EventUniqMap γm Le.*1.*1 e ∗
      ⌜ Ie = list_to_set Le.*1.*1 ⌝.

Definition not_finalized_epoch_info γe γm ehist e : vProp :=
  ∃ γi γg Le,
    ⎡ mono_list_idx_own γe e (γi, γg) ⎤ ∗
    ⎡ mono_list_auth_own γi 1 Le ⎤ ∗
    observed_by_guard γg Le.*1.*1 ∗
    EventUniqMap γm Le.*1.*1 e ∗
    ⌜ ehist !! e = Some (list_to_set Le.*1.*1) ⌝.

Definition epoch_history_auth_def γ ehist : vProp :=
  ∃ γe γm EL EM,
    ⌜ γ = encode (γe, γm) ⌝ ∗
    ⎡ mono_list_auth_own γe 1 EL ⎤ ∗ ⌜ length EL = length ehist ⌝ ∗
    ⎡ ghost_map_auth γm 1 EM ⎤ ∗ ⌜ dom EM = fold_hist ehist ⌝ ∗
    finalized_epochs_info γe γm (take (length ehist - 2) ehist) ∗
    not_finalized_epoch_info γe γm ehist (length ehist - 2) ∗
    not_finalized_epoch_info γe γm ehist (length ehist - 1) ∗
    ⌜ 4 ≤ length ehist ⌝.
Definition epoch_history_auth_aux : seal (@epoch_history_auth_def). Proof. by eexists. Qed.
Definition epoch_history_auth := unseal (@epoch_history_auth_aux).
Definition epoch_history_auth_eq : @epoch_history_auth = _ := seal_eq _.

(* Tracks how many guards `gcnt` exist in the epoch `e` *)
Definition epoch_history_guards_def γ e (gcnt : nat) : vProp :=
  ∃ γe γm γi γg GL,
    ⌜ γ = encode (γe, γm) ⌝ ∗
    ⎡ mono_list_idx_own γe e (γi, γg) ⎤ ∗
    ⎡ mono_list_auth_own γg 1 GL ⎤ ∗ ⌜ gcnt = length GL ⌝.
Definition epoch_history_guards_aux : seal (@epoch_history_guards_def). Proof. by eexists. Qed.
Definition epoch_history_guards := unseal (@epoch_history_guards_aux).
Definition epoch_history_guards_eq : @epoch_history_guards = _ := seal_eq _.

(* Remembers views of all events generated by this guard *)
Definition epoch_history_guard_def γ e (idx : nat) : vProp :=
  ∃ γe γm γi γg γo OL V,
    ⌜ γ = encode (γe, γm) ⌝ ∗
    ⎡ mono_list_idx_own γe e (γi, γg) ⎤ ∗
    ⎡ mono_list_idx_own γg idx γo ⎤ ∗
    (* OL : observation list *)
    ⎡ mono_list_auth_own γo 1 OL ⎤ ∗
    ⊒V ∗
    [∗ list] ev ∈ OL,
      ∃ V' γp, ⌜ V' ⊑ V ⌝ ∗
        (∃ idx, ⎡ mono_list_idx_own γi idx (ev, V', γp) ⎤).
Definition epoch_history_guard_aux : seal (@epoch_history_guard_def). Proof. by eexists. Qed.
Definition epoch_history_guard := unseal (@epoch_history_guard_aux).
Definition epoch_history_guard_eq : @epoch_history_guard = _ := seal_eq _.

(* Persistent snapshot of single epoch of `epoch_history_auth` *)
Definition epoch_history_snap_def γ e Ie : vProp :=
  ∃ γe γm γi γg Le,
    ⌜ γ = encode (γe, γm) ⌝ ∗
    ⎡ mono_list_idx_own γe e (γi, γg) ⎤ ∗
    ⎡ mono_list_lb_own γi Le ⎤ ∗
    ⌜ Ie ⊆ list_to_set Le.*1.*1 ⌝.
Definition epoch_history_snap_aux : seal (@epoch_history_snap_def). Proof. by eexists. Qed.
Definition epoch_history_snap := unseal (@epoch_history_snap_aux).
Definition epoch_history_snap_eq : @epoch_history_snap = _ := seal_eq _.

(* Finalized epochs when advanced to epoch e. *)
Definition epoch_history_finalized_def γ (ehistF : list (gset positive)) : vProp :=
  ∃ γe γm V,
    ⌜ γ = encode (γe, γm) ⌝ ∗ ⊒V ∗
    [∗ list] e↦Ie ∈ ehistF,
      ∃ γi γg Le,
        ⎡ mono_list_idx_own γe e (γi, γg) ⎤ ∗
        ⎡ mono_list_auth_pown γi Le ⎤ ∗
        EventUniqMap γm Le.*1.*1 e ∗
        ⌜ Ie = list_to_set Le.*1.*1
        ∧ ∀ V', V' ∈ Le.*1.*2 → V' ⊑ V ⌝.
Definition epoch_history_finalized_aux : seal (@epoch_history_finalized_def). Proof. by eexists. Qed.
Definition epoch_history_finalized := unseal (@epoch_history_finalized_aux).
Definition epoch_history_finalized_eq : @epoch_history_finalized = _ := seal_eq _.

(* Persistent connection between event id `i` and associated persistent resource `P` *)
(* This is necessary when retrieving `P` from `epoch_history_finalized` for all finalized events `i` *)
Definition epoch_event_info_def γ (i : positive) (P : vProp) : vProp :=
  ∃ γe γm e eidx γi γg V γp,
    ⌜ γ = encode (γe, γm) ⌝ ∗
    ⎡ mono_list_idx_own γe e (γi, γg) ⎤ ∗
    ⎡ mono_list_idx_own γi eidx (i, V, γp) ⎤ ∗
    ⎡ i ↪[γm]□ (e, eidx) ⎤ ∗
    saved_vProp_own γp DfracDiscarded P ∗ @{V} P.
Definition epoch_event_info_aux : seal (@epoch_event_info_def). Proof. by eexists. Qed.
Definition epoch_event_info := unseal (@epoch_event_info_aux).
Definition epoch_event_info_eq : @epoch_event_info = _ := seal_eq _.

End defs.

Section rules.
Context `{!epoch_historyG Σ}.
Implicit Types
  (γ γi γg γo γp : gname) (ehist ehistF : list (gset positive))
  (e : nat) (Ie : gset positive) (Le : list (positive * view * gname))
  (EL : list (gname * gname)) (GL : list gname) (OL : list positive)
  (ev : positive) (EM : gmap positive (nat * nat)).
Notation vProp := (vProp Σ).

Local Ltac solve_lookup := (apply lookup_lt_is_Some_2; lia).

(* Typeclass Instances *)

Global Instance epoch_history_auth_timeless : ∀ γ ehist, Timeless (epoch_history_auth γ ehist).
Proof. rewrite epoch_history_auth_eq. apply _. Qed.
Global Instance epoch_history_auth_objective : ∀ γ ehist, Objective (epoch_history_auth γ ehist).
Proof. rewrite epoch_history_auth_eq. apply _. Qed.
Global Instance epoch_history_guards_objective : ∀ γ e gcnt, Objective (epoch_history_guards γ e gcnt).
Proof. rewrite epoch_history_guards_eq. apply _. Qed.
Global Instance epoch_history_guards_timeless : ∀ γ e gcnt, Timeless (epoch_history_guards γ e gcnt).
Proof. rewrite epoch_history_guards_eq. apply _. Qed.
Global Instance epoch_history_guard_timeless : ∀ γ e idx, Timeless (epoch_history_guard γ e idx).
Proof. rewrite epoch_history_guard_eq. apply _. Qed.
Global Instance epoch_history_snap_timeless : ∀ γ e Ie, Timeless (epoch_history_snap γ e Ie).
Proof. rewrite epoch_history_snap_eq. apply _. Qed.
Global Instance epoch_history_snap_objective : ∀ γ e Ie, Objective (epoch_history_snap γ e Ie).
Proof. rewrite epoch_history_snap_eq. apply _. Qed.
Global Instance epoch_history_snap_persistent : ∀ γ e Ie, Persistent (epoch_history_snap γ e Ie).
Proof. rewrite epoch_history_snap_eq. apply _. Qed.
Global Instance epoch_history_finalized_timeless : ∀ γ ehist, Timeless (epoch_history_finalized γ ehist).
Proof. rewrite epoch_history_finalized_eq. apply _. Qed.
Global Instance epoch_history_finalized_persistent : ∀ γ ehist, Persistent (epoch_history_finalized γ ehist).
Proof. rewrite epoch_history_finalized_eq. apply _. Qed.
Global Instance epoch_event_info_objective : ∀ γ i P, Objective (epoch_event_info γ i P).
Proof. rewrite epoch_event_info_eq. apply _. Qed.
Global Instance epoch_event_info_persistent : ∀ γ i P, Persistent P → Persistent (epoch_event_info γ i P).
Proof. rewrite epoch_event_info_eq. apply _. Qed.

(* foldr union and fold_hist *)

Lemma foldr_union_start S ehist :
  foldr union S ehist = fold_hist ehist ∪ S.
Proof.
  revert S.
  unfold fold_hist. induction ehist using rev_ind; intros.
  - set_solver.
  - do 2 rewrite foldr_snoc. rewrite union_empty_r_L.
    do 2 rewrite IHehist. set_solver.
Qed.

Lemma fold_hist_singleton unlinked :
  fold_hist [unlinked] = unlinked.
Proof. set_solver. Qed.

Lemma fold_hist_app ehist1 ehist2 :
  fold_hist (ehist1 ++ ehist2) =
  fold_hist ehist1 ∪ fold_hist ehist2.
Proof. unfold fold_hist. by rewrite foldr_app foldr_union_start. Qed.

Lemma fold_hist_snoc ehist unlinked :
  fold_hist (ehist ++ [unlinked]) = fold_hist ehist ∪ unlinked.
Proof. rewrite fold_hist_app. set_solver. Qed.

Lemma elem_of_fold_hist ehist i :
  i ∈ fold_hist ehist ↔
  ∃ e unlinked_e, ehist !! e = Some unlinked_e ∧ i ∈ unlinked_e.
Proof.
  induction ehist using rev_ind.
  { set_solver. }
  rewrite fold_hist_snoc elem_of_union.
  split; intros.
  - destruct H.
    + apply IHehist in H as [e [ue [He1 He2]]].
      exists e, ue. split; auto.
      by rewrite lookup_app He1.
    + exists (length ehist), x. by rewrite snoc_lookup.
  - destruct H as [e [ue [He1 He2]]].
    apply lookup_app_Some in He1 as [He1|[He1 He3]].
    + left. apply IHehist. eauto.
    + right. replace x with ue; auto.
      rewrite list_lookup_singleton_Some in He3.
      by destruct He3.
Qed.

Lemma not_elem_of_fold_hist ehist i :
  i ∉ fold_hist ehist ↔
  ∀ e unlinked_e, ehist !! e = Some unlinked_e → i ∉ unlinked_e.
Proof.
  rewrite elem_of_fold_hist. split; intros.
  - intro. apply H. eauto.
  - intro. destruct H0 as [e [ue [He1 He2]]]. by eapply H.
Qed.

Lemma ehist_elem_in_fold_hist ehist i unlinked :
  ehist !! i = Some unlinked →
  unlinked ⊆ fold_hist ehist.
Proof.
  induction ehist using rev_ind.
  { naive_solver. }
  intros. rewrite fold_hist_snoc.
  rewrite lookup_app_Some in H. destruct H as [H|[H1 H2]].
  - set_solver.
  - rewrite list_lookup_singleton_Some in H2. destruct H2; set_solver.
Qed.

Lemma fold_hist_prefix ehist1 ehist2 :
  ehist1 `prefix_of` ehist2 →
  fold_hist ehist1 ⊆ fold_hist ehist2.
Proof.
  intros. apply prefix_cut in H.
  rewrite H fold_hist_app. set_solver.
Qed.

Lemma fold_hist_insert_prefix ehist e1 e2 i :
  fold_hist (take e1 ehist) ⊆ fold_hist (take e1 (alter (union {[i]}) e2 ehist)).
Proof.
  rewrite elem_of_subseteq. intros j jIN.
  rewrite elem_of_fold_hist in jIN.
  destruct jIN as (e & Ie & He & jIe).
  rewrite lookup_take_Some in He. destruct He as [He LTe].

  destruct (decide (e = e2)) as [->|NEQe].
  - rewrite elem_of_fold_hist. exists e2,({[i]} ∪ Ie). split; [|set_solver +jIe].
    rewrite lookup_take_Some. split; [|done].
    rewrite list_lookup_alter He /=. done.
  - rewrite elem_of_fold_hist. exists e,Ie. split; [|done].
    rewrite lookup_take_Some. split; [|done].
    rewrite list_lookup_alter_ne; [|lia]. done.
Qed.

(* Main rules *)
Lemma epoch_history_alloc :
  ⊢ |==> ∃ γ,
      (* Authoritative ownership of epoch history *)
      epoch_history_auth γ [∅; ∅; ∅; ∅] ∗
      (* No guards are currently activated for epochs 0, 1, 2, 3 *)
      epoch_history_guards γ 0 0 ∗
      epoch_history_guards γ 1 0 ∗
      epoch_history_guards γ 2 0 ∗
      epoch_history_guards γ 3 0 ∗
      (* Initial two epochs are already finalized *)
      @{∅} epoch_history_finalized γ [∅; ∅].
Proof.
  (* Allocate ghost resources for epoch 0 *)
  iMod (mono_list_own_alloc (@nil (positive * view * gname))) as (γi0) "[Hγi0● _]".
  iMod (mono_list_own_alloc (@nil gname)) as (γg0) "[Hγg0● _]".
  iMod (mono_list_auth_own_into_pown with "Hγi0●") as "#Hγi0●".

  (* Allocate ghost resources for epoch 1 *)
  iMod (mono_list_own_alloc (@nil (positive * view * gname))) as (γi1) "[Hγi1● #Hγi1◯]".
  iMod (mono_list_own_alloc (@nil gname)) as (γg1) "[Hγg1● _]".
  iMod (mono_list_auth_own_into_pown with "Hγi1●") as "#Hγi1●".

  (* Allocate ghost resources for epoch 2 *)
  iMod (mono_list_own_alloc (@nil (positive * view * gname))) as (γi2) "[Hγi2● #Hγi2◯]".
  iMod (mono_list_own_alloc (@nil gname)) as (γg2) "[Hγg2● _]".

  (* Allocate ghost resources for epoch 3 *)
  iMod (mono_list_own_alloc (@nil (positive * view * gname))) as (γi3) "[Hγi3● #Hγi3◯]".
  iMod (mono_list_own_alloc (@nil gname)) as (γg3) "[Hγg3● _]".

  (* Allocate more ghosts *)
  iMod (mono_list_own_alloc [(γi0, γg0); (γi1, γg1); (γi2, γg2); (γi3, γg3)]) as (γe) "[Hγe● #Hγe◯]".
  iMod (@ghost_map_alloc_empty _ positive (nat * nat)) as (γm) "Hγm●".
  remember (encode (γe, γm)) as γ eqn:Hγ.

  iModIntro. iExists γ. iSplitL "Hγe● Hγm● Hγi2● Hγi3●"; last iSplitL "Hγg0●";
    last iSplitL "Hγg1●"; last iSplitL "Hγg2●"; last iSplitL.
  - rewrite epoch_history_auth_eq. iFrame "Hγe● Hγm●". simpl. iSplitR; [done|]. iSplitR; [done|].
    iSplitR. { rewrite dom_empty_L !union_empty_l_L. done. }
    iSplitR; last iSplitL "Hγi2●"; last iSplitL.
    + rewrite /finalized_epochs_info /=. iSplitL; last iSplitL; [..|done].
      * iDestruct (mono_list_idx_own_get 0 with "Hγe◯") as "IDX"; [done|]. iFrame "IDX Hγi0●".
        iSplitL; [by iApply big_sepL_nil|]. iSplitL; [by iApply big_sepL_nil|].
        iPureIntro. simpl. done.
      * iDestruct (mono_list_idx_own_get 1 with "Hγe◯") as "IDX"; [done|]. iFrame "IDX Hγi1●".
        iSplitL; [by iApply big_sepL_nil|]. iSplitL; [by iApply big_sepL_nil|].
        iPureIntro. simpl. done.
    + iDestruct (mono_list_idx_own_get 2 with "Hγe◯") as "IDX"; [done|]. iFrame "Hγi2● IDX".
      iSplitL; [by iApply big_sepL_nil|]. iSplitL; [by iApply big_sepL_nil|].
      iPureIntro. simpl. done.
    + iDestruct (mono_list_idx_own_get 3 with "Hγe◯") as "IDX"; [done|]. iFrame "Hγi3● IDX".
      iSplitL; [by iApply big_sepL_nil|]. iSplitL; [by iApply big_sepL_nil|].
      iPureIntro. simpl. done.
    + done.
  - rewrite epoch_history_guards_eq. iFrame. repeat iExists _. iSplitR; [done|].
    iDestruct (mono_list_idx_own_get 0 with "Hγe◯") as "IDX"; [done|]. iFrame "IDX".
    iPureIntro. done.
  - rewrite epoch_history_guards_eq. iFrame. repeat iExists _. iSplitR; [done|].
    iDestruct (mono_list_idx_own_get 1 with "Hγe◯") as "IDX"; [done|]. iFrame "IDX".
    iPureIntro. done.
  - rewrite epoch_history_guards_eq. iFrame. repeat iExists _. iSplitR; [done|].
    iDestruct (mono_list_idx_own_get 2 with "Hγe◯") as "IDX"; [done|]. iFrame "IDX".
    iPureIntro. done.
  - rewrite epoch_history_guards_eq. iFrame. repeat iExists _. iSplitR; [done|].
    iDestruct (mono_list_idx_own_get 3 with "Hγe◯") as "IDX"; [done|]. iFrame "IDX".
    iPureIntro. done.
  - rewrite epoch_history_finalized_eq. iExists _,_,∅. iSplitR; [done|]. iSplitR; [done|].
    iDestruct (mono_list_idx_own_get 0 with "Hγe◯") as "$"; [done|].
    iDestruct (mono_list_idx_own_get 1 with "Hγe◯") as "$"; [done|].
    iFrame "Hγi0● Hγi1●". rewrite /EventUniqMap /=. iPureIntro. split_and!; try done.
    + intros V' IN. rewrite elem_of_list_lookup in IN. destruct IN as [i Hi]. done.
    + intros V' IN. rewrite elem_of_list_lookup in IN. destruct IN as [i Hi]. done.
Qed.

(* Make a new guard in an epoch `e` *)
(* Note: making a new guard in old epoch is possible,
   but inserting a new event in old epoch is disallowed by `epoch_history_register_event` rule *)
Lemma epoch_history_new_guard γ e gcnt :
  epoch_history_guards γ e gcnt ==∗
  epoch_history_guards γ e (gcnt + 1) ∗
  (* Initially guard does not released any view,
     so it starts from base view ∅ *)
  @{∅} epoch_history_guard γ e gcnt.
Proof.
  iIntros "Gs". rewrite epoch_history_guards_eq.
  iDestruct "Gs" as (?????) "(%Hγ & #IDXe & Hγg● & ->)".

  iMod (mono_list_own_alloc (@nil positive)) as (γo) "[Hγo● _]".
  iMod (mono_list_auth_own_update (GL ++ [γo]) with "Hγg●") as "[Hγg● #Hγg◯]".
  { by apply prefix_app_r. }
  iDestruct (mono_list_idx_own_get (length GL) with "Hγg◯") as "IDXgcnt".
  { by rewrite lookup_app_1_eq. }

  iModIntro. iSplitL "Hγg●".
  - repeat iExists _. iSplitR; [done|]. iFrame "Hγg● IDXe".
    iPureIntro. rewrite app_length /=. lia.
  - rewrite epoch_history_guard_eq. iExists _,_,_,_,_,_,∅. iSplitR; [done|].
    iFrame "IDXe IDXgcnt Hγo●". iSplitR; [done|]. simpl. done.
Qed.

Lemma epoch_history_guards_epoch_valid γ ehist e gcnt :
  epoch_history_auth γ ehist -∗
  epoch_history_guards γ e gcnt -∗
  ⌜ e < length ehist ⌝.
Proof.
  iIntros "Auth Guards". rewrite epoch_history_auth_eq epoch_history_guards_eq.
  iDestruct "Auth" as (????) "(%Hγ & Hγe● & %EQlen & _)".
  iDestruct "Guards" as (?????) "(%Hγ' & #IDXe & _)".
  encode_agree Hγ.
  iDestruct (mono_list_auth_idx_lookup with "Hγe● IDXe") as %He.
  iPureIntro. rewrite -EQlen -lookup_lt_is_Some He. done.
Qed.

Lemma epoch_history_guard_epoch_valid γ ehist e idx :
  epoch_history_auth γ ehist -∗
  epoch_history_guard γ e idx -∗
  ⌜ e < length ehist ⌝.
Proof.
  iIntros "Auth Guard". rewrite epoch_history_auth_eq epoch_history_guard_eq.
  iDestruct "Auth" as (????) "(%Hγ & Hγe● & %EQlen & _)".
  iDestruct "Guard" as (???????) "(%Hγ' & #IDXe & _)".
  encode_agree Hγ.
  iDestruct (mono_list_auth_idx_lookup with "Hγe● IDXe") as %He.
  iPureIntro. rewrite -EQlen -lookup_lt_is_Some He. done.
Qed.

(* Add a new event `i` to the epoch `e` *)
Lemma epoch_history_register_event γ ehist idx e i (P : vProp) :
  length ehist - 2 ≤ e →
  i ∉ fold_hist ehist →
  epoch_history_auth γ ehist -∗
  epoch_history_guard γ e idx -∗
  P ==∗
  epoch_history_auth γ (alter (union {[i]}) e ehist) ∗
  epoch_history_guard γ e idx ∗
  epoch_event_info γ i P.
Proof.
  iIntros (CONDe FRESHi) "Auth Guard P".
  rewrite epoch_history_auth_eq epoch_history_guard_eq.

  iDestruct "Auth" as (????) "(%Hγ & Hγe● & %EQlen & Hγm● & %EQdom & FEI & NFEI1 & NFEI2 & %CONDle)".
  iDestruct "Guard" as (???????) "(%Hγ' & #IDXe & #IDXidx & Hγo● & #⊒V & #BIGOL)".
  encode_agree Hγ.

  iAssert (⌜ e < length ehist ⌝)%I with "[-]" as %LTe.
  { iDestruct (mono_list_auth_idx_lookup with "Hγe● IDXe") as %He.
    iPureIntro. rewrite -EQlen -lookup_lt_is_Some He. done. }

  set ehist' := alter (union {[i]}) e ehist.
  iDestruct (view_at_intro_incl with "P ⊒V") as (V') "(#⊒V' & %LeVV' & P@V')".
  iMod (saved_vProp_alloc DfracDiscarded P) as (γp) "#Hγp"; [done|].

  destruct (decide (e = length ehist - 1)) as [->|NEQe].
  - iDestruct "NFEI2" as (???) "(IDXe' & Hγi● & #OBS & #UM & %He)".
    iDestruct (mono_list_idx_agree with "IDXe IDXe'") as %[<- <-]%pair_inj. iClear "IDXe'".

    iMod (mono_list_auth_own_update (Le ++ [(i, V', γp)]) with "Hγi●") as "[Hγi● #Hγi◯]".
    { by apply prefix_app_r. }
    iMod (mono_list_auth_own_update (OL ++ [i]) with "Hγo●") as "[Hγo● #Hγo◯]".
    { by apply prefix_app_r. }
    iMod (ghost_map_insert_persist i (length ehist - 1, length Le) with "Hγm●") as "[Hγm● #i↪γm]".
    { rewrite -not_elem_of_dom EQdom. done. }

    iModIntro. iSplitL "Hγe● Hγm● FEI NFEI1 Hγi●"; last iSplitR "P@V'".
    + repeat iExists _. iSplitR; [done|]. rewrite alter_length take_alter; [|lia].
      iFrame "Hγe● Hγm● FEI". iSplitR; [done|]. iSplitR.
      { iPureIntro. rewrite dom_insert_L EQdom. subst ehist'.
        rewrite -{3}(take_drop (length ehist - 1) ehist).
        rewrite -{1}(take_drop (length ehist - 1) ehist).
        rewrite alter_app_r_alt; [|by rewrite take_length; lia].
        rewrite take_length Nat.min_l; [|lia].
        rewrite (_: length ehist - 1 - (length ehist - 1) = 0); [|lia].
        erewrite drop_S; [|done]. simpl.
        have EQ : ∀ (x : gset positive) (a b : list (gset positive)), a ++ x :: b = a ++ [x] ++ b.
        { clear. intros. simplify_list_eq. done. }
        rewrite !EQ !fold_hist_app /=. set_solver-. }

      iSplitL "NFEI1"; last iSplitL; [..|done].
      * iDestruct "NFEI1" as (???) "($ & $ & $ & $ & %H)".
        iPureIntro. rewrite list_lookup_alter_ne; [done|]. lia.
      * iFrame "Hγi● IDXe". iSplitL; last iSplitL.
        -- rewrite /observed_by_guard !fmap_app big_sepL_snoc.
           iFrame "OBS IDXidx".
           iDestruct (mono_list_idx_own_get (length OL) with "Hγo◯") as "$".
           rewrite lookup_app_1_eq. done.
        -- rewrite !fmap_app. iApply big_sepL_snoc. iFrame "UM". simpl.
           rewrite !fmap_length. iFrame "i↪γm".
        -- iPureIntro.
           have iNIN : i ∉ Le.*1.*1.
           { unfold not. intros IN. apply FRESHi.
             rewrite elem_of_fold_hist. eexists. eexists. split; [exact He|].
             rewrite elem_of_list_to_set. done. }

           rewrite list_lookup_alter He !fmap_app list_to_set_app_L /= union_empty_r_L.
           rewrite (_: {[i]} ∪ list_to_set Le.*1.*1 = list_to_set Le.*1.*1 ∪ {[i]}); [|set_solver-]. done.
    + iFrame. iFrame "IDXe IDXidx ⊒V'". iExists _. iSplitR; [done|]. iApply big_sepL_snoc. iSplitL.
      * iApply (big_sepL_impl with "BIGOL"). iModIntro. iIntros (k x Hx) "H".
        iDestruct "H" as (V'' γp') "[%LeV''V $]". iPureIntro. solve_lat.
      * iDestruct (mono_list_idx_own_get (length Le) with "Hγi◯") as "$".
        { rewrite lookup_app_1_eq. done. } done.
    + rewrite epoch_event_info_eq. iFrame "IDXe Hγp P@V' i↪γm". iSplitR; [done|].
      iDestruct (mono_list_idx_own_get (length Le) with "Hγi◯") as "$".
      rewrite lookup_app_1_eq. done.
  - have EQe : e = length ehist - 2 by lia. subst e.
    iDestruct "NFEI1" as (???) "(IDXe' & Hγi● & #OBS & #UM & %He)".
    iDestruct (mono_list_idx_agree with "IDXe IDXe'") as %[<- <-]%pair_inj. iClear "IDXe'".

    iMod (mono_list_auth_own_update (Le ++ [(i, V', γp)]) with "Hγi●") as "[Hγi● #Hγi◯]".
    { by apply prefix_app_r. }
    iMod (mono_list_auth_own_update (OL ++ [i]) with "Hγo●") as "[Hγo● #Hγo◯]".
    { by apply prefix_app_r. }
    iMod (ghost_map_insert_persist i (length ehist - 2, length Le) with "Hγm●") as "[Hγm● #i↪γm]".
    { rewrite -not_elem_of_dom EQdom. done. }

    iModIntro. iSplitL "Hγe● Hγm● FEI NFEI2 Hγi●"; last iSplitR "P@V'".
    + repeat iExists _. iSplitR; [done|]. rewrite alter_length take_alter; [|lia].
      iFrame "Hγe● Hγm● FEI". iSplitR; [done|]. iSplitR.
      { iPureIntro. rewrite dom_insert_L EQdom. subst ehist'.
        rewrite -{3}(take_drop (length ehist - 2) ehist).
        rewrite -{1}(take_drop (length ehist - 2) ehist).
        rewrite alter_app_r_alt; [|by rewrite take_length; lia].
        rewrite take_length Nat.min_l; [|lia].
        rewrite (_: length ehist - 2 - (length ehist - 2) = 0); [|lia].
        erewrite drop_S; [|done]. simpl.
        have EQ : ∀ (x : gset positive) (a b : list (gset positive)), a ++ x :: b = a ++ [x] ++ b.
        { clear. intros. simplify_list_eq. done. }
        rewrite !EQ !fold_hist_app /=. set_solver-. }

      iSplitR "NFEI2"; last iSplitL; [..|done].
      * iFrame "Hγi● IDXe". iSplitL; last iSplitL.
        -- rewrite /observed_by_guard !fmap_app big_sepL_snoc.
           iFrame "OBS IDXidx".
           iDestruct (mono_list_idx_own_get (length OL) with "Hγo◯") as "$".
           rewrite lookup_app_1_eq. done.
        -- rewrite !fmap_app. iApply big_sepL_snoc. iFrame "UM". simpl.
           rewrite !fmap_length. iFrame "i↪γm".
        -- iPureIntro.
           have iNIN : i ∉ Le.*1.*1.
           { unfold not. intros IN. apply FRESHi.
             rewrite elem_of_fold_hist. eexists. eexists. split; [exact He|].
             rewrite elem_of_list_to_set. done. }

           rewrite list_lookup_alter He !fmap_app list_to_set_app_L /= union_empty_r_L.
           rewrite (_: {[i]} ∪ list_to_set Le.*1.*1 = list_to_set Le.*1.*1 ∪ {[i]}); [|set_solver-]. done.
      * iDestruct "NFEI2" as (???) "($ & $ & $ & $ & %H)".
        iPureIntro. rewrite list_lookup_alter_ne; [done|]. lia.
    + iFrame. iFrame "IDXe IDXidx ⊒V'". iExists _. iSplitR; [done|]. iApply big_sepL_snoc. iSplitL.
      * iApply (big_sepL_impl with "BIGOL"). iModIntro. iIntros (k x Hx) "H".
        iDestruct "H" as (V'' γp') "[%LeV''V $]". iPureIntro. solve_lat.
      * iDestruct (mono_list_idx_own_get (length Le) with "Hγi◯") as "$".
        { rewrite lookup_app_1_eq. done. } done.
    + rewrite epoch_event_info_eq. iFrame "IDXe Hγp P@V' i↪γm". iSplitR; [done|].
      iDestruct (mono_list_idx_own_get (length Le) with "Hγi◯") as "$".
      rewrite lookup_app_1_eq. done.
Qed.

(* Advance epoch by 1 *)
Lemma epoch_history_advance γ ehist :
  epoch_history_auth γ ehist ==∗
  epoch_history_auth γ (ehist ++ [∅]) ∗
  epoch_history_guards γ (length ehist) 0.
Proof.
  iIntros "Auth". rewrite epoch_history_auth_eq epoch_history_guards_eq.
  iDestruct "Auth" as (????) "(%Hγ & Hγe● & %EQlen & Hγm● & %EQdom & FEI & NFEI1 & NFEI2 & %CONDle)".

  iMod (mono_list_own_alloc (@nil (positive * view * gname))) as (γi) "[Hγi● _]".
  iMod (mono_list_own_alloc (@nil gname)) as (γg) "[Hγg● _]".
  iMod (mono_list_auth_own_update (EL ++ [(γi,γg)]) with "Hγe●") as "[Hγe● #Hγe◯]".
  { by apply prefix_app_r. }

  iDestruct "NFEI1" as (γi' γg' Le') "(#IDXpp & Hγi'● & #OBS & #UM & %CONDpp)".
  iMod (mono_list_auth_own_into_pown with "Hγi'●") as "#Hγi'●".
  iModIntro. iSplitR "Hγg●".
  - iFrame "Hγe● Hγm●". iSplitR; [done|]. rewrite !app_length /=. iSplitR; [iPureIntro; lia|].
    iSplitR. { iPureIntro. rewrite fold_hist_snoc. set_solver. }
    iSplitL "FEI"; last iSplitL "NFEI2"; last iSplitL.
    + rewrite /finalized_epochs_info (_: length ehist + 1 - 2 = S (length ehist - 2)); [|lia].
      rewrite take_app_le; [|lia]. erewrite take_S_r; [|done].
      iApply big_sepL_snoc. iFrame "FEI". rewrite take_length Nat.min_l; [|lia].
      iFrame "IDXpp Hγi'● OBS UM". iPureIntro. done.
    + rewrite (_: length ehist + 1 - 2 = length ehist - 1); [|lia].
      iDestruct "NFEI2" as (???) "($&$&$&$& %H)".
      iPureIntro. rewrite lookup_app_l; [done|]. lia.
    + iFrame "Hγi●". rewrite Nat.add_sub.
      iDestruct (mono_list_idx_own_get (length ehist) with "Hγe◯") as "$".
      { rewrite -EQlen lookup_app_1_eq. done. }
      rewrite /observed_by_guard /EventUniqMap /=. iPureIntro.
      rewrite lookup_app_1_eq. split_and!; try done.
    + iPureIntro. lia.
  - iFrame. repeat iExists _. iSplitR; [done|].
    iDestruct (mono_list_idx_own_get (length ehist) with "Hγe◯") as "$"; [|done].
    rewrite -EQlen lookup_app_1_eq. done.
Qed.

Lemma epoch_history_snapshot_get γ e ehist Ie :
  ehist !! e = Some Ie →
  epoch_history_auth γ ehist -∗
  epoch_history_snap γ e Ie.
Proof.
  iIntros (HIe) "Auth". rewrite epoch_history_auth_eq epoch_history_snap_eq.
  iDestruct "Auth" as (????) "(%Hγ & Hγe● & %EQlen & Hγm● & %EQdom & FEI & NFEI1 & NFEI2 & %CONDle)".
  apply lookup_lt_Some in HIe as LTe.

  destruct (decide (e = length ehist - 1)) as [->|NEQe];
  last destruct (decide (e = length ehist - 2)) as [->|NEQe'].
  - iDestruct "NFEI2" as (???) "(#IDXe & Hγi● & OBS & UM & %He)".
    iDestruct (mono_list_lb_own_get with "Hγi●") as "#Hγi◯".
    rewrite HIe in He. inversion He. subst Ie. clear He.
    iFrame "IDXe Hγi◯". iExists _. iSplitR; [done|]. done.
  - iDestruct "NFEI1" as (???) "(#IDXe & Hγi● & OBS & UM & %He)".
    iDestruct (mono_list_lb_own_get with "Hγi●") as "#Hγi◯".
    rewrite HIe in He. inversion He. subst Ie. clear He.
    iFrame "IDXe Hγi◯". iExists _. iSplitR; [done|]. done.
  - iDestruct (big_sepL_lookup _ _ e with "FEI") as "H".
    { rewrite lookup_take_Some. split; [done|]. lia. }
    iDestruct "H" as (???) "(IDXe & Hγi● & OBS & UM & ->)".
    iDestruct (mono_list_lb_own_get_from_pown with "Hγi●") as "Hγi◯".
    iFrame "IDXe Hγi◯". iExists _. iSplitR; [done|]. done.
Qed.

Lemma epoch_history_auth_snap γ e ehist Ie :
  epoch_history_auth γ ehist -∗
  epoch_history_snap γ e Ie -∗
  ⌜ ∃ Ie_auth, ehist !! e = Some Ie_auth ∧ Ie ⊆ Ie_auth ⌝.
Proof.
  iIntros "Auth #Snap". rewrite epoch_history_auth_eq epoch_history_snap_eq.
  iDestruct "Auth" as (????) "(%Hγ & Hγe● & %EQlen & Hγm● & %EQdom & FEI & NFEI1 & NFEI2 & %CONDle)".
  iDestruct "Snap" as (?????) "(%Hγ' & IDXe & Hγi◯ & %Sub)".
  encode_agree Hγ.
  iDestruct (mono_list_auth_idx_lookup with "Hγe● IDXe") as %ELe.
  apply lookup_lt_Some in ELe as LTe.
  have [Ie' HIe'] : is_Some (ehist !! e) by rewrite lookup_lt_is_Some; lia.

  destruct (decide (e = length ehist - 1)) as [->|NEQe];
  last destruct (decide (e = length ehist - 2)) as [->|NEQe'].
  - iDestruct "NFEI2" as (?? Le') "(#IDXe' & Hγi● & OBS & UM & %He)".
    iDestruct (mono_list_idx_agree with "IDXe IDXe'") as %[<- <-]%pair_inj. iClear "IDXe'".
    iDestruct (mono_list_auth_lb_valid with "Hγi● Hγi◯") as %[_ PRE].

    iPureIntro. eexists. split; [done|]. etransitivity; [exact Sub|].
    destruct PRE as [l Hl]. rewrite Hl !fmap_app list_to_set_app. set_solver-.
  - iDestruct "NFEI1" as (?? Le') "(#IDXe' & Hγi● & OBS & UM & %He)".
    iDestruct (mono_list_idx_agree with "IDXe IDXe'") as %[<- <-]%pair_inj. iClear "IDXe'".
    iDestruct (mono_list_auth_lb_valid with "Hγi● Hγi◯") as %[_ PRE].

    iPureIntro. eexists. split; [done|]. etransitivity; [exact Sub|].
    destruct PRE as [l Hl]. rewrite Hl !fmap_app list_to_set_app. set_solver-.
  - iDestruct (big_sepL_lookup _ _ e with "FEI") as "H".
    { rewrite lookup_take_Some. split; [done|]. lia. }
    iDestruct "H" as (?? Le') "(IDXe' & Hγi● & OBS & UM & ->)".
    iDestruct (mono_list_idx_agree with "IDXe IDXe'") as %[<- <-]%pair_inj. iClear "IDXe'".
    iDestruct (mono_list_auth_pown_lb_valid with "Hγi● Hγi◯") as %PRE.

    iPureIntro. eexists. split; [done|]. etransitivity; [exact Sub|].
    destruct PRE as [l Hl]. rewrite Hl !fmap_app list_to_set_app. set_solver-.
Qed.

Lemma epoch_history_finalized_snap γ e ehistF Ie :
  e < length ehistF →
  epoch_history_finalized γ ehistF -∗
  epoch_history_snap γ e Ie -∗
  ⌜ ∃ Ie', ehistF !! e = Some Ie' ∧ Ie ⊆ Ie' ⌝.
Proof.
  iIntros (LTe) "#Fin #Snap". rewrite epoch_history_finalized_eq epoch_history_snap_eq.
  iDestruct "Fin" as (?? V) "(%Hγ & ⊒V & BIGehistF)".
  iDestruct "Snap" as (?????) "(%Hγ' & IDXe & Hγi◯ & %Sub)".
  encode_agree Hγ.

  have [Ie' HIe'] : is_Some (ehistF !! e) by rewrite lookup_lt_is_Some.
  iDestruct (big_sepL_lookup with "BIGehistF") as "H"; [exact HIe'|].
  iDestruct "H" as (?? Le') "(IDXe' & Hγi● & UM & [-> _])".
  iDestruct (mono_list_idx_agree with "IDXe IDXe'") as %[<- <-]%pair_inj. iClear "IDXe'".
  iDestruct (mono_list_auth_pown_lb_valid with "Hγi● Hγi◯") as %PRE.

  iPureIntro. eexists. split; [done|]. etransitivity; [exact Sub|].
  destruct PRE as [l Hl]. rewrite Hl !fmap_app list_to_set_app. set_solver-.
Qed.

Lemma epoch_history_grow_finalized γ ehist k gcnt :
  k < length ehist - 2 →
  epoch_history_auth γ ehist -∗
  epoch_history_finalized γ (take k ehist) -∗
  epoch_history_guards γ k gcnt -∗
  (* Condition: we collect all released view by guards *)
  ([∗ list] idx ∈ seq 0 gcnt, epoch_history_guard γ k idx) -∗
  (* Conclusion: we can extend `epoch_history_finalized` *)
  epoch_history_finalized γ (take (S k) ehist).
Proof.
  iIntros (LTk) "Auth #Fin Guards BIGguard".
  rewrite epoch_history_auth_eq epoch_history_finalized_eq.
  rewrite epoch_history_guards_eq epoch_history_guard_eq.

  iDestruct "Auth" as (????) "(%Hγ & Hγe● & %EQlen & Hγm● & %EQdom & FEI & NFEI1 & NFEI2 & %CONDle)".
  iDestruct "Fin" as (?? V) "(%Hγ' & ⊒V & BIGehistF)".
  encode_agree Hγ.
  iDestruct "Guards" as (?????) "(%Hγ' & #IDXe & Hγg● & ->)".
  encode_agree Hγ.
  iDestruct (view_at_intro_incl with "BIGguard ⊒V") as (V') "(#⊒V' & %LeVV' & BIGguard@V')".

  have [Ie HIe] : is_Some (ehist !! k) by rewrite lookup_lt_is_Some; lia.
  iExists _,_,V'. iSplitR; [done|]. iFrame "⊒V'". erewrite take_S_r; [|done].
  iApply big_sepL_snoc. iSplitR.
  - iApply (big_sepL_impl with "BIGehistF"). iModIntro.
    iIntros (idx ev Hev) "H". iDestruct "H" as (???) "($&$&$& [-> %H])".
    iPureIntro. split; [done|]. intros V'' IN. etransitivity; [|exact LeVV']. by apply H.
  - rewrite take_length Nat.min_l; [|lia]. iFrame "IDXe".
    iDestruct (big_sepL_lookup _ _ k with "FEI") as "H".
    { rewrite lookup_take_Some. split; [done|]. lia. }
    iDestruct "H" as (???) "(IDXe' & #Hγi● & #OBS & #UM & ->)".
    iDestruct (mono_list_idx_agree with "IDXe IDXe'") as %[<- <-]%pair_inj. iClear "IDXe'".
    iFrame "Hγi● UM". iSplitR; [done|]. iIntros (V'' IN).

    rewrite elem_of_list_lookup in IN. destruct IN as [i Hi].
    apply lookup_lt_Some in Hi as LTi. rewrite !fmap_length in LTi.
    have [[[ev V'''] γp] Hi'] : is_Some (Le !! i) by rewrite lookup_lt_is_Some.
    rewrite !list_lookup_fmap Hi' in Hi. inversion Hi. subst V'''. clear Hi. rename Hi' into Hi.

    iDestruct (big_sepL_lookup _ _ i with "OBS") as "H".
    { rewrite !list_lookup_fmap Hi. done. }
    iDestruct "H" as (??) "[IDXgidx [%idx IDXidx]]". simpl.

    iDestruct (mono_list_auth_idx_lookup with "Hγg● IDXgidx") as %GLgidx.
    apply lookup_lt_Some in GLgidx as LTgidx. iClear "BIGehistF".
    rewrite (big_sepL_lookup _ _ gidx); last first.
    { rewrite lookup_seq_lt; [|lia]. rewrite Nat.add_0_l. done. }
    iDestruct "BIGguard@V'" as (?????? V''') "(%Hγ' & #IDXe' & #IDXgidx' & Hγo● & ⊒V'''@V' & BIG)".
    encode_agree Hγ.
    iEval (rewrite view_at_objective_iff) in "IDXe' IDXgidx' Hγo● BIG".
    iEval (rewrite view_at_unfold monPred_at_in) in "⊒V'''@V'".
    iDestruct "⊒V'''@V'" as %LeV'''V'.

    iDestruct (mono_list_idx_agree with "IDXe IDXe'") as %[<- <-]%pair_inj. iClear "IDXe'".
    iDestruct (mono_list_idx_agree with "IDXgidx IDXgidx'") as %<-. iClear "IDXgidx'".
    iDestruct (mono_list_auth_idx_lookup with "Hγo● IDXidx") as %OLidx.
    iDestruct (big_sepL_lookup with "BIG") as "H"; [exact OLidx|].
    iDestruct "H" as (V'''' ?) "[%LeV'''V''' [%idx' #IDXidx']]".

    iDestruct (mono_list_auth_pown_idx_lookup with "Hγi● IDXidx'") as %Hidx'.
    iAssert (⌜ idx' = i ⌝)%I with "[-]" as %->.
    { have H1 : Le.*1.*1 !! i = Some ev by rewrite !list_lookup_fmap Hi.
      have H2 : Le.*1.*1 !! idx' = Some ev by rewrite !list_lookup_fmap Hidx'.
      iDestruct (big_sepL_lookup with "UM") as "H1"; [exact H1|].
      iDestruct (big_sepL_lookup with "UM") as "H2"; [exact H2|].
      iDestruct (ghost_map_elem_agree with "H1 H2") as %EQ. inversion EQ. done. }

    rewrite Hi in Hidx'. inversion Hidx'. subst V'''' γp0. clear Hidx'.
    iPureIntro. solve_lat.
Qed.

(* `epoch_history_finalized` has enough view to get `P` *)
Lemma epoch_history_finalized_acc γ ehistF i P :
  i ∈ fold_hist ehistF →
  epoch_history_finalized γ ehistF -∗
  epoch_event_info γ i P -∗
  P.
Proof.
  iIntros (iIN) "#Fin Info". rewrite epoch_history_finalized_eq epoch_event_info_eq.
  iDestruct "Fin" as (?? V) "(%Hγ & ⊒V & BIGehistF)".
  iDestruct "Info" as (?????? V' ?) "(%Hγ' & #IDXe & #IDXeidx & #i↪γm & #Hγp & P)".
  encode_agree Hγ.

  rewrite elem_of_fold_hist in iIN.
  destruct iIN as (e' & Ie' & HIe' & iIN).
  iDestruct (big_sepL_lookup with "BIGehistF") as "H"; [exact HIe'|].
  iDestruct "H" as (γi' γg' Le) "(IDXe' & Hγi● & UM & [-> %LE])".

  rewrite elem_of_list_to_set elem_of_list_lookup in iIN.
  destruct iIN as [eidx' Heidx'].
  iDestruct (big_sepL_lookup with "UM") as "i↪γm'"; [exact Heidx'|].
  iDestruct (ghost_map_elem_agree with "i↪γm i↪γm'") as %[<- <-]%pair_inj. iClear "i↪γm'".
  iDestruct (mono_list_idx_agree with "IDXe IDXe'") as %[<- <-]%pair_inj. iClear "IDXe'".

  iDestruct (mono_list_auth_pown_idx_lookup with "Hγi● IDXeidx") as %Heidx.
  iDestruct (view_at_mono_2 _ V with "P") as "P".
  { apply LE. rewrite elem_of_list_lookup. exists eidx.
    rewrite !list_lookup_fmap Heidx. done. }

  iDestruct (view_at_elim with "⊒V P") as "P". iFrame "P".
Qed.

Lemma epoch_history_get_finalized γ ehist :
  epoch_history_auth γ ehist -∗
  ∃ V, @{V} epoch_history_finalized γ (take (length ehist - 2) ehist).
Proof.
  iIntros "Auth". rewrite epoch_history_auth_eq epoch_history_finalized_eq.
  iDestruct "Auth" as (????) "(%Hγ & Hγe● & %EQlen & Hγm● & %EQdom & FEI & NFEI1 & NFEI2 & %CONDle)".

  iClear "NFEI1 NFEI2 Hγe● Hγm●".
  move: (length ehist - 2) => gen.
  iInduction gen as [|gen] "IH".
  { iExists ∅. iExists _,_,∅. rewrite take_0 big_sepL_nil. iSplitR; [done|]. iSplitR; [done|]. done. }

  destruct (le_lt_dec (length ehist) gen) as [LE|LT].
  { rewrite !take_ge; [|lia..].
    iApply ("IH" with "FEI"). }

  have [Ie HIe] : is_Some (ehist !! gen).
  { rewrite lookup_lt_is_Some. lia. }
  erewrite take_S_r; [|done].
  iDestruct (big_sepL_snoc with "FEI") as "[FEI H]".
  iDestruct "H" as (???) "(#IDX & #Hγi● & #OBS & #UM & ->)".
  iDestruct ("IH" with "FEI") as (V) "Fin".

  have [V' [LeVV' CONDV']] : ∃ V', V ⊑ V' ∧ (∀ V'', V'' ∈ Le.*1.*2 → V'' ⊑ V').
  { clear HIe. induction Le as [|x Le IH] using rev_ind.
    - exists V. split; [done|]. intros V'' IN. simpl in IN.
      by rewrite elem_of_nil in IN.
    - destruct IH as (V' & LeVV' & CONDV').
      exists (V' ⊔ x.1.2). split; [solve_lat|]. intros V'' IN.
      rewrite !fmap_app /= elem_of_app elem_of_list_singleton in IN.
      destruct IN as [IN | ->].
      + apply CONDV' in IN. solve_lat.
      + solve_lat. }

  iExists V'. iExists _,_,V'. iSplitR; [done|]. iSplitR; [done|].
  rewrite big_sepL_snoc. iSplitL "Fin".
  - iDestruct "Fin" as (?? V'') "(%Hγ' & ⊒V''@V & BIG)".
    encode_agree Hγ.
    iEval (rewrite view_at_unfold monPred_at_in) in "⊒V''@V".
    iDestruct "⊒V''@V" as %LeV''V.
    iApply (view_at_mono with "BIG"); [solve_lat|]. iIntros "BIG".
    iApply (big_sepL_impl with "BIG"). iModIntro.
    iIntros (e' Ie' HIe') "H".

    iDestruct "H" as (?? Le') "($&$&$& [-> %COND])". iPureIntro. split; [done|].
    intros V''' IN. apply COND in IN. solve_lat.
  - iFrame "IDX Hγi● UM". iPureIntro. done.
Qed.

Lemma epoch_history_finalized_prefix γ ehist ehistF :
  epoch_history_auth γ ehist -∗
  epoch_history_finalized γ ehistF -∗
  ⌜ ehistF `prefix_of` (take (length ehist - 2) ehist) ⌝.
Proof.
  iIntros "Auth #Fin". rewrite epoch_history_auth_eq epoch_history_finalized_eq.
  iDestruct "Auth" as (????) "(%Hγ & Hγe● & %EQlen & Hγm● & %EQdom & FEI & NFEI1 & NFEI2 & %CONDle)".
  iDestruct "Fin" as (?? V) "(%Hγ' & ⊒V & BIGehistF)".
  encode_agree Hγ.

  iInduction ehistF as [|Ie ehistF] "IH" using rev_ind.
  { iPureIntro. by apply prefix_nil. }

  iDestruct (big_sepL_snoc with "BIGehistF") as "[BIGehistF' H]".
  iDestruct ("IH" with "BIGehistF' Hγe● Hγm● FEI NFEI1 NFEI2") as %PRE. iClear "IH BIGehistF BIGehistF'".
  apply prefix_length in PRE as LElen. rewrite take_length Nat.min_l in LElen; [|lia].
  iDestruct "H" as (???) "(IDX & Hγi● & UM & [-> %CONDV])".

  destruct (decide (length ehistF = length ehist - 2)) as [EQlenehistF|NEQlenehistF].
  { iExFalso. rewrite EQlenehistF.
    iDestruct "NFEI1" as (???) "(IDX' & Hγi●' & _)".
    iDestruct (mono_list_idx_agree with "IDX IDX'") as %[<- <-]%pair_inj. iClear "IDX'".
    iDestruct (mono_list_auth_own_pown_agree with "Hγi●' Hγi●") as %[LT _]. done. }

  have [Ie HIe] : is_Some (ehist !! (length ehistF)) by rewrite lookup_lt_is_Some; lia.
  iDestruct (big_sepL_lookup _ _ (length ehistF) with "FEI") as "H".
  { rewrite lookup_take_Some. split; [done|]. lia. }
  iDestruct "H" as (???) "(IDX' & Hγi●' & _ & _ & ->)".
  iDestruct (mono_list_idx_agree with "IDX IDX'") as %[<- <-]%pair_inj. iClear "IDX'".
  iDestruct (mono_list_auth_pown_agree with "Hγi● Hγi●'") as %<-. iClear "Hγi●'".

  iPureIntro. destruct PRE as [l Hl].
  apply (f_equal ((!!) (length ehistF))) in Hl as Hlookup.
  rewrite lookup_app_r in Hlookup; [|lia]. rewrite (_: length ehistF - length ehistF = 0) in Hlookup; [|lia].
  rewrite lookup_take in Hlookup; [|lia]. rewrite HIe in Hlookup. symmetry in Hlookup.

  exists (drop 1 l). rewrite Hl. destruct l as [|x l]; [done|].
  inversion Hlookup. subst x. clear Hlookup. simpl. rewrite drop_0. clear.
  simplify_list_eq. done.
Qed.

Lemma epoch_history_finalized_valid γ ehistF ehistF' :
  epoch_history_finalized γ ehistF -∗
  epoch_history_finalized γ ehistF' -∗
  ⌜ ehistF `prefix_of` ehistF' ∨ ehistF' `prefix_of` ehistF ⌝.
Proof.
  iAssert (∀ ehistF ehistF', ⌜ length ehistF ≤ length ehistF' ⌝ -∗
    epoch_history_finalized γ ehistF -∗ epoch_history_finalized γ ehistF' -∗
    ⌜ ehistF `prefix_of` ehistF' ⌝)%I with "[]" as "COND".
  { clear. iIntros (ehistF ehistF' LElen) "#Fin #Fin'".
    rewrite epoch_history_finalized_eq.
    iDestruct "Fin" as (?? V) "(%Hγ & ⊒V & BIGehistF)".
    iDestruct "Fin'" as (?? V') "(%Hγ' & ⊒V' & BIGehistF')".
    encode_agree Hγ.

    iInduction ehistF as [|Ie ehistF] "IH" using rev_ind.
    { iPureIntro. apply prefix_nil. }

    rewrite app_length /= in LElen.
    iDestruct (big_sepL_snoc with "BIGehistF") as "[BIGehistFa HIe]".
    iDestruct ("IH" with "[] BIGehistFa") as %PRE; [iPureIntro; lia|].
    iClear "IH BIGehistF BIGehistFa".

    iDestruct "HIe" as (???) "(IDX & Hγi● & _ & [-> _])".
    have [Ie' HIe'] : is_Some (ehistF' !! (length ehistF)).
    { rewrite lookup_lt_is_Some. lia. }
    iDestruct (big_sepL_lookup with "BIGehistF'") as "H"; [exact HIe'|].
    iDestruct "H" as (?? Le') "(IDX' & Hγi●' & _ & [-> _])".
    iDestruct (mono_list_idx_agree with "IDX IDX'") as %[<- <-]%pair_inj. iClear "IDX'".
    iDestruct (mono_list_auth_pown_agree with "Hγi● Hγi●'") as %<-. iClear "Hγi●'".

    iPureIntro. destruct PRE as [l Hl].
    apply (f_equal ((!!) (length ehistF))) in Hl as Hlookup.
    rewrite lookup_app_r in Hlookup; [|lia].
    rewrite (_: length ehistF - length ehistF = 0) in Hlookup; [|lia].
    rewrite HIe' in Hlookup. destruct l as [|x l]; [done|].
    inversion Hlookup. subst x. clear Hlookup.

    exists l. rewrite Hl. clear. simplify_list_eq. done. }

  iIntros "Fin Fin'".
  destruct (le_lt_dec (length ehistF) (length ehistF')) as [LE|LT].
  - iDestruct ("COND" with "[] Fin Fin'") as %PRE; [iPureIntro; lia|].
    iPureIntro. by left.
  - iDestruct ("COND" with "[] Fin' Fin") as %PRE; [iPureIntro; lia|].
    iPureIntro. by right.
Qed.

Lemma epoch_history_finalized_agree γ ehistF ehistF' :
  length ehistF = length ehistF' →
  epoch_history_finalized γ ehistF -∗
  epoch_history_finalized γ ehistF' -∗
  ⌜ ehistF = ehistF' ⌝.
Proof.
  iIntros (EQlen) "Fin Fin'".
  iDestruct (epoch_history_finalized_valid with "Fin Fin'") as %[PRE|PRE].
  - iPureIntro. eapply prefix_length_eq; [done|]. lia.
  - iPureIntro. symmetry. eapply prefix_length_eq; [done|]. lia.
Qed.

Lemma epoch_event_info_agree γ i P P' :
  epoch_event_info γ i P -∗
  epoch_event_info γ i P' -∗
  ▷ (P ≡ P').
Proof.
  iIntros "Info Info'".
  rewrite epoch_event_info_eq.

  iDestruct "Info" as (????????) "(%Hγ & IDXe & IDXeidx & i↪γm & Hγp & _)".
  iDestruct "Info'" as (????????) "(%Hγ' & IDXe' & IDXeidx' & i↪γm' & Hγp' & _)".
  encode_agree Hγ.

  iDestruct (ghost_map_elem_agree with "i↪γm i↪γm'") as %[<- <-]%pair_inj. iClear "i↪γm'".
  iDestruct (mono_list_idx_agree with "IDXe IDXe'") as %[<- <-]%pair_inj. iClear "IDXe'".
  iDestruct (mono_list_idx_agree with "IDXeidx IDXeidx'") as %EQ. iClear "IDXeidx'".
  inversion EQ. subst V0 γp0. clear EQ.

  iDestruct (saved_vProp_agree with "Hγp Hγp'") as "$".
Qed.

Lemma epoch_history_auth_guards γ ehist e gcnt :
  epoch_history_auth γ ehist -∗
  epoch_history_guards γ e gcnt -∗
  ⌜ e < length ehist ⌝.
Proof.
  iIntros "Auth Guards". rewrite epoch_history_auth_eq epoch_history_guards_eq.
  iDestruct "Auth" as (????) "(%Hγ & Hγe● & %EQlen & Hγm● & %EQdom & FEI & NFEI1 & NFEI2 & %CONDle)".
  iDestruct "Guards" as (?????) "(%Hγ' & #IDXe & Hγg● & ->)".
  encode_agree Hγ.

  iDestruct (mono_list_auth_idx_lookup with "Hγe● IDXe") as %He.
  apply lookup_lt_Some in He. iPureIntro. lia.
Qed.

Lemma epoch_history_auth_guard γ ehist e idx :
  epoch_history_auth γ ehist -∗
  epoch_history_guard γ e idx -∗
  ⌜ e < length ehist ⌝.
Proof.
  iIntros "Auth Guard". rewrite epoch_history_auth_eq epoch_history_guard_eq.
  iDestruct "Auth" as (????) "(%Hγ & Hγe● & %EQlen & Hγm● & %EQdom & FEI & NFEI1 & NFEI2 & %CONDle)".
  iDestruct "Guard" as (???????) "(%Hγ' & #IDXe & #IDXidx & Hγo● & #⊒V & #BIGOL)".
  encode_agree Hγ.

  iDestruct (mono_list_auth_idx_lookup with "Hγe● IDXe") as %He.
  apply lookup_lt_Some in He. iPureIntro. lia.
Qed.

Lemma epoch_history_event_unique γ ehist :
  epoch_history_auth γ ehist -∗
  ⌜ ∀ e e' Ie Ie' i,
      ehist !! e = Some Ie →
      ehist !! e' = Some Ie' →
      i ∈ Ie → i ∈ Ie' → e = e' ∧ Ie = Ie' ⌝.
Proof.
  iIntros "Auth". rewrite epoch_history_auth_eq.
  iDestruct "Auth" as (????) "(%Hγ & Hγe● & %EQlen & Hγm● & %EQdom & FEI & NFEI1 & NFEI2 & %CONDle)".

  iIntros (e e' Ie Ie' i HIe HIe' iIe iIe').

  iAssert (□ (∀ e Ie i,
    ⌜ ehist !! e = Some Ie ∧ i ∈ Ie ⌝ -∗
    finalized_epochs_info γe γm (take (length ehist - 2) ehist) -∗
    not_finalized_epoch_info γe γm ehist (length ehist - 2) -∗
    not_finalized_epoch_info γe γm ehist (length ehist - 1) -∗
    ∃ eidx, ⎡ i ↪[γm]□ (e, eidx) ⎤))%I with "[]" as "#GET".
  { clear e e' Ie Ie' i HIe HIe' iIe iIe'. iModIntro.
    iIntros (e Ie i) "[%HIe %iIN] FEI NFEI1 NFEI2".
    apply lookup_lt_Some in HIe as LTe.

    destruct (decide (e = length ehist - 1)) as [->|NEQ1];
    last destruct (decide (e = length ehist - 2)) as [->|NEQ2].
    - iDestruct "NFEI2" as (???) "(IDX & Hγi● & OBS & UM & %He)".
      rewrite HIe in He. inversion He. subst Ie. clear He.

      rewrite elem_of_list_to_set elem_of_list_lookup in iIN.
      destruct iIN as [eidx Heidx].
      iDestruct (big_sepL_lookup with "UM") as "$". done.
    - iDestruct "NFEI1" as (???) "(IDX & Hγi● & OBS & UM & %He)".
      rewrite HIe in He. inversion He. subst Ie. clear He.

      rewrite elem_of_list_to_set elem_of_list_lookup in iIN.
      destruct iIN as [eidx Heidx].
      iDestruct (big_sepL_lookup with "UM") as "$". done.
    - iDestruct (big_sepL_lookup _ _ e with "FEI") as "H".
      { rewrite lookup_take_Some. split; [done|]. lia. }
      iDestruct "H" as (???) "(IDX & Hγi● & OBS & UM & ->)".

      rewrite elem_of_list_to_set elem_of_list_lookup in iIN.
      destruct iIN as [eidx Heidx].
      iDestruct (big_sepL_lookup with "UM") as "$". done. }

  iDestruct ("GET" $! e Ie i with "[] FEI NFEI1 NFEI2") as (eidx) "#i↪γm"; [done|].
  iDestruct ("GET" $! e' Ie' i with "[] FEI NFEI1 NFEI2") as (eidx') "#i↪γm'"; [done|].
  iDestruct (ghost_map_elem_agree with "i↪γm i↪γm'") as %[<- <-]%pair_inj.
  rewrite HIe in HIe'. inversion HIe'. done.
Qed.

Lemma epoch_history_auth_event γ ehist i P :
  epoch_history_auth γ ehist -∗
  epoch_event_info γ i P -∗
  ⌜ i ∈ fold_hist ehist ⌝.
Proof.
  iIntros "Auth Info". rewrite epoch_history_auth_eq epoch_event_info_eq.
  iDestruct "Auth" as (????) "(%Hγ & Hγe● & %EQlen & Hγm● & %EQdom & FEI & NFEI1 & NFEI2 & %CONDle)".
  iDestruct "Info" as (????????) "(%Hγ' & IDXe & IDXeidx & i↪γm & Hγp & _)".
  encode_agree Hγ.

  iDestruct (ghost_map_lookup with "Hγm● i↪γm") as %H.
  iPureIntro. rewrite -EQdom elem_of_dom H. done.
Qed.

End rules.
