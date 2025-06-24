From iris.base_logic.lib Require Import ghost_map.
From gpfsl.logic Require Import new_delete atomics readonly_ptsto logatom.
From gpfsl.examples.logic Require Import mono_list.

From iris.proofmode Require Import tactics.
From gpfsl.logic Require Import lifting proofmode.

From gpfsl.examples Require Import list_helper loc_helper map_seq.
From gpfsl.examples.smr Require Import notation code_slot_bag spec_slot_bag.
From gpfsl.examples.smr.helpers Require Import encode list.

From iris.prelude Require Import options.

Set Printing Projections.

Class slot_bagG Σ := SlotBagG {
  #[local] slot_bag_mono_listG_gname :: mono_listG gname Σ;
  #[local] slot_bag_mono_listG_loc_view :: mono_listG (loc * view) Σ;
  #[local] slot_bag_mono_listG_time_oloc_view_view :: mono_listG (time * (option loc * view) * view) Σ;
  #[local] slot_bag_ghost_mapG_loc_gnames :: ghost_mapG Σ loc (gname * gname);
}.

Definition slot_bagΣ : gFunctors :=
  #[ mono_listΣ gname;
     mono_listΣ (loc * view);
     mono_listΣ (time * (option loc * view) * view);
     ghost_mapΣ loc (gname * gname) ].

Global Instance subG_slot_bagΣ {Σ} :
  subG slot_bagΣ Σ → slot_bagG Σ.
Proof. solve_inG. Qed.

(* TODO: cleanup comments *)
(* cleanup unused lemmas *)

Section slot_bag.
Context `{!noprolG Σ, !atomicG Σ, !ro_ptstoG Σ, !slot_bagG Σ}.
Notation vProp := (vProp Σ).

Implicit Types
  (γ γhd γm γxs γvs γsg : gname)
  (vs : list (option loc * view))
  (sbvmap : gmap loc (list (option loc * view)))
  (slist sslist : list loc)
  (sVs ssVs : list (loc * view))
  (tvVs stvVs : list (time * (option loc * view) * view))
  (stvVmap : gmap loc (list (time * (option loc * view) * view)))
  (vgnlist svgnlist: list gname)
  (sgnmap : gmap loc (gname * gname)).

(* toHeadHist, toValueHist *)

Definition toHeadHist (t0 : time) (V0 : view) (sVs : list (loc * view)) : absHist :=
  let olVs := (None, V0) :: ((λ '(l, V), (Some l, V)) <$> sVs) in
  map_seqP t0 ((λ olv, (#(oloc_to_lit olv.1), olv.2)) <$> olVs).

Fixpoint toValueHist (tvVs : list (time * (option loc * view) * view)) : absHist :=
  match tvVs with
  | [] => ∅
  | (tv, (v, V), Vv) :: tvVs => <[tv := (#(oloc_to_lit v), Vv)]> (toValueHist tvVs)
  end.

(* domain relation *)

Definition domain_of {V} slist (smap : gmap loc V) :=
  ∀ slot, slot ∈ slist ↔ is_Some (smap !! slot).

(* physical contents *)

Fixpoint phys_list_rec γsg rsVs : vProp :=
  match rsVs with
  | [] => True
  | (slot, Vh) :: rsVs => ∃ γn γv,
    ⎡ slot ↪[γsg]□ (γn, γv) ⎤ ∗
    @{Vh} (slot >> slotNext) ro⊒{γn} #(oloc_to_lit (head rsVs.*1)) ∗
    phys_list_rec γsg rsVs
  end.

Definition phys_list γsg sVs : vProp :=
  phys_list_rec γsg (reverse sVs).

Definition slot_phys γsg sVs idx slot Vh tvVs : vProp :=
  ∃ γn γv tv0 V0 Vv0 Vvb Vn,
    ⌜ head tvVs = Some (tv0, (None, V0), Vv0) ∧
      Sorted (<)%positive tvVs.*1.*1 ∧
      Forall (λ '(_, (_, V), Vv), V ⊑ Vv) tvVs ⌝ ∗
    ⎡ slot ↪[γsg]□ (γn, γv) ⎤ ∗
    @{Vh ⊔ Vn} (slot >> slotNext) ro↦{γn} #(oloc_to_lit (last (take idx sVs.*1))) ∗
    @{Vh} (slot >> slotValue) sn⊒{γv} toValueHist [(tv0, (None, V0), Vv0)] ∗
    @{Vvb} (slot >> slotValue) sw↦{γv} toValueHist tvVs.

Definition phys_map γsg Vh0 sVs sbvmap stvVmap : vProp :=
  ⌜ domain_of sVs.*1 sbvmap ∧ domain_of sVs.*1 stvVmap ∧ Sorted (⊑) (Vh0 :: sVs.*2)⌝ ∗
  phys_list γsg sVs ∗
  ([∗ list] idx ↦ '(slot, Vh) ∈ sVs, ∃ tvVs,
    ⌜ stvVmap !! slot = Some tvVs ∧ sbvmap !! slot = Some tvVs.*1.*2 ⌝ ∗
    slot_phys γsg sVs idx slot Vh tvVs).

Definition ghost_slot_bag γm γsg slist sbvmap stvVmap vgnlist sgnmap : vProp :=
  ⌜ domain_of slist sbvmap ∧ domain_of slist stvVmap ∧ domain_of slist sgnmap ∧ length slist = length vgnlist⌝ ∗
  ⎡ mono_list_auth_own γm 1 vgnlist ⎤ ∗
  ([∗ list] idx ↦ slot ∈ slist, ∃ γvs tvVs,
    ⌜ stvVmap !! slot = Some tvVs ∧ sbvmap !! slot = Some tvVs.*1.*2 ∧
      tvVs ≠ []⌝ ∗
    ⎡ mono_list_idx_own γm idx γvs ⎤ ∗
    ⎡ mono_list_auth_own γvs (1/2) tvVs ⎤) ∗
  ⎡ ghost_map_auth γsg 1 sgnmap ⎤.

(* slot and bag definitions *)

Definition Slot γ (slotBag slot : loc) (idx : nat) vs : vProp :=
  tc_opaque (
  ∃ (γhd γm γxs γvs γsg γn γv : gname) t0 (Vh0 Vh V : view) v tvVs,
    ⌜ γ = encode (γhd, γm, γxs, γsg, t0, Vh0) ∧
      vs = tvVs.*1.*2 ∧ last vs = Some (v, V) ∧
      Sorted (<)%positive tvVs.*1.*1 ∧
      Forall (λ '(_, (_, V), Vv), V ⊑ Vv) tvVs ⌝ ∗
    ⎡ slot ↪[γsg]□ (γn, γv) ⎤ ∗
    (slot >> slotValue) sw⊒{γv} toValueHist tvVs ∗
    ⎡ mono_list_idx_own γm idx γvs ⎤ ∗
    ⎡ mono_list_auth_own γvs (1/2) tvVs ⎤ ∗
    ⎡ mono_list_idx_own γxs idx (slot, Vh) ⎤ ∗
    (slotBag >> slotBagHead) sn⊒{γhd} {[(t0 +p (idx + 1)) := (#slot, Vh)]}
  )%I.

Definition SeenSlot γ (slotBag slot : loc) (idx : nat) svs : vProp :=
  ∃ (γhd γm γxs γvs γsg γn γv : gname) t0 (Vh0 Vh V : view) v stvVs ζ idx',
    ⌜ γ = encode (γhd, γm, γxs, γsg, t0, Vh0) ∧
      svs = stvVs.*1.*2 ∧ last svs = Some (v, V) ∧
      Sorted (<)%positive stvVs.*1.*1 ∧
      Forall (λ '(_, (_, V), Vv), V ⊑ Vv) stvVs ∧
      (idx ≤ idx')%nat ∧ is_Some (ζ !! (t0 +p (idx' + 1)))⌝ ∗
    ⎡ slot ↪[γsg]□ (γn, γv) ⎤ ∗
    (slot >> slotValue) sn⊒{γv} toValueHist stvVs ∗
    ⎡ mono_list_idx_own γm idx γvs ⎤ ∗
    ⎡ mono_list_lb_own γvs stvVs ⎤ ∗
    ⎡ mono_list_idx_own γxs idx (slot, Vh) ⎤ ∗
    (slotBag >> slotBagHead) sn⊒{γhd} ζ.

Definition IsSlotBag γ (slotBag : loc) : vProp :=
  ∃ (γhd γm γxs γsg : gname) (t0 : time) (Vh0 : view) ζ0,
    ⌜ γ = encode (γhd, γm, γxs, γsg, t0, Vh0) ⌝ ∗
    (slotBag >> slotBagHead) sn⊒{γhd} ζ0.

Definition SlotBag γ (slotBag : loc) sbvmap slist : vProp :=
  ∃ (γhd γm γxs γsg : gname) t0 Vh0 Vhb sVs stvVmap vgnlist sgnmap,
    ⌜ slist = sVs.*1 ∧
      γ = encode (γhd, γm, γxs, γsg, t0, Vh0) ⌝ ∗
    let ζ := toHeadHist t0 Vh0 sVs in
    @{Vhb} (slotBag >> slotBagHead) at↦{γhd} ζ ∗
    phys_map γsg Vh0 sVs sbvmap stvVmap ∗
    ghost_slot_bag γm γsg slist sbvmap stvVmap vgnlist sgnmap ∗
    ⎡ mono_list_auth_own γxs 1 sVs ⎤.

Definition SeenSlotList γ (slotBag : loc) sslist : vProp :=
  ∃ (γhd γm γxs γsg : gname) (t0 : time) Vh0 Vh ssVs Vs svgnlist,
    ⌜ sslist = ssVs.*1 ∧ Vs ++ [Vh] = Vh0 :: ssVs.*2 ∧
      γ = encode (γhd, γm, γxs, γsg, t0, Vh0) ∧
      length sslist = length svgnlist ⌝ ∗
    let ζ := {[(t0 +p (length ssVs)) := (#(oloc_to_lit (last sslist)), Vh)]} in
    (slotBag >> slotBagHead) sn⊒{γhd} ζ ∗
    ([∗ list] idx ↦ slot ∈ sslist, ∃ γvs γn γv tv0 V0 Vv0,
      ⌜ svgnlist !! idx = Some γvs ∧ V0 ⊑ Vv0 ⌝ ∗
      ⎡ slot ↪[γsg]□ (γn, γv) ⎤ ∗
      (slot >> slotNext) ro⊒{γn} #(oloc_to_lit (last (take idx ssVs.*1))) ∗
      (slot >> slotValue) sn⊒{γv} toValueHist [(tv0, (None, V0), Vv0)] ∗
      ⎡ mono_list_lb_own γvs [(tv0, (None, V0), Vv0)] ⎤) ∗
    ⎡ mono_list_lb_own γm svgnlist ⎤ ∗
    ⎡ mono_list_lb_own γxs ssVs ⎤.

(* Fixpoint seq_bag_list (hd : lit) (vs : list (option loc)) : vProp :=
  match vs with
  | [] => ⌜hd = NULL⌝
  | v :: vs =>
    ∃ (l : loc) (hd' : lit), ⌜hd = LitLoc l⌝ ∗
      (l >> seqNodeValue) ↦ #(oloc_to_lit v) ∗
      (l >> seqNodeNext) ↦ #hd' ∗
      seq_bag_list hd' vs
  end.

Definition SeqBag (seqBag : loc) (vs : list (option loc)) : vProp :=
  ∃ (hd : lit),
    (seqBag >> seqHead) ↦ #hd ∗
    seq_bag_list hd vs. *)

(* Typeclass Instances *)

Global Instance phys_list_rec_timeless γsg rsVs : Timeless (phys_list_rec γsg rsVs).
Proof. induction rsVs as [|[s V]]; apply _. Qed.
Global Instance phys_list_rec_objective γsg rsVs : Objective (phys_list_rec γsg rsVs).
Proof. induction rsVs as [|[s V]]; apply _. Qed.
Global Instance phys_list_rec_persistent γsg rsVs : Persistent (phys_list_rec γsg rsVs).
Proof. induction rsVs as [|[s V]]; apply _. Qed.

Global Instance phys_list_timeless γsg sVs : Timeless (phys_list γsg sVs).
Proof. apply _. Qed.
Global Instance phys_list_objective γsg sVs : Objective (phys_list γsg sVs).
Proof. apply _. Qed.
Global Instance phys_list_persistent γsg sVs : Persistent (phys_list γsg sVs).
Proof. apply _. Qed.

Global Instance phys_map_timeless γsg Vh0 sVs sbvmap stvVmap : Timeless (phys_map γsg Vh0 sVs sbvmap stvVmap).
Proof.
  repeat apply bi.sep_timeless; [apply _..|].
  apply big_sepL_timeless. intros i [s Vh]. apply _.
Qed.
Global Instance phys_map_objective γsg Vh0 sVs sbvmap stvVmap : Objective (phys_map γsg Vh0 sVs sbvmap stvVmap).
Proof.
  repeat apply sep_objective; [apply _..|].
  apply big_sepL_objective. intros i [s Vh]. apply _.
Qed.

Global Instance ghost_slot_bag_timeless γm γsg slist sbvmap stvVmap vgnlist sgnmap :
  Timeless (ghost_slot_bag γm γsg slist sbvmap stvVmap vgnlist sgnmap).
Proof. apply _. Qed.
Global Instance ghost_slot_bag_objective γm γsg slist sbvmap stvVmap vgnlist sgnmap :
  Objective (ghost_slot_bag γm γsg slist sbvmap stvVmap vgnlist sgnmap).
Proof. apply _. Qed.

Global Instance Slot_Timeless γ slotBag slot idx vs : Timeless (Slot γ slotBag slot idx vs).
Proof. unfold Slot, tc_opaque. apply _. Qed.

Global Instance SeenSlot_Timeless γ slotBag slot idx vs :
  Timeless (SeenSlot γ slotBag slot idx vs).
Proof. repeat (apply bi.exist_timeless; intro). apply _. Qed.
Global Instance SeenSlot_Persistent γ slotBag slot idx vs :
  Persistent (SeenSlot γ slotBag slot idx vs).
Proof. apply _. Qed.

Global Instance IsSlotBag_Timeless γ slotBag : Timeless (IsSlotBag γ slotBag).
Proof. apply _. Qed.
Global Instance IsSlotBag_Persistent γ slotBag : Persistent (IsSlotBag γ slotBag).
Proof. apply _. Qed.

Global Instance SlotBag_Timeless γ slotBag sbvmap slist : Timeless (SlotBag γ slotBag sbvmap slist).
Proof. apply _. Qed.
Global Instance SlotBag_Objective γ slotBag sbvmap slist : Objective (SlotBag γ slotBag sbvmap slist).
Proof. apply _. Qed.

Global Instance SeenSlotList_Persistent γ slotBag slist : Persistent (SeenSlotList γ slotBag slist).
Proof. apply _. Qed.

(* Sorted lemmas *)

Lemma Sorted_snoc {A : Type} `{!Transitive R} (l : list A) (a : A) :
  Sorted R (l ++ [a]) ↔ Sorted R l ∧ TlRel R a l.
Proof.
  split; [|intros []; apply Sorted_snoc; auto].
  intros H.
  split.
  - apply Sorted_StronglySorted in H; [|auto].
    apply StronglySorted_app_inv_l in H.
    apply StronglySorted_Sorted in H. auto.
  - destruct l as [|b l'] using rev_ind; constructor.
    rewrite -app_assoc in H.
    apply Sorted_StronglySorted in H; [|auto].
    apply StronglySorted_app_inv_r in H.
    apply StronglySorted_Sorted in H.
    inversion H as [|??? H']; subst. inversion H'. auto.
Qed.

Lemma Sorted_prefix {A : Type} `{!Transitive R} (l k : list A) :
  k `prefix_of` l → Sorted R l → Sorted R k.
Proof.
  unfold prefix. intros [l' ->] H.
  apply Sorted_StronglySorted in H; [|auto].
  apply StronglySorted_app_inv_l in H.
  apply StronglySorted_Sorted in H. auto.
Qed.

Lemma Sorted_snoc_forall {A : Type} `{!Transitive R} (l : list A) (a : A) :
  Sorted R (l ++ [a]) → Forall (λ x, R x a) l.
Proof.
  intros H. apply Sorted_StronglySorted in H; [|auto].
  induction l as [|x l IHl]; [constructor|].
  rewrite -app_comm_cons in H. inversion H. subst.
  constructor.
  - by apply Forall_snoc_inv in H3 as [??].
  - apply (IHl H2).
Qed.

Lemma Sorted_snoc_forall' {A : Type} `{!Transitive R, !Reflexive R}
                          (l : list A) (a : A) :
  Sorted R (l ++ [a]) → Forall (λ x, R x a) (l ++ [a]).
Proof.
  intros H. apply Forall_app. split.
  - by apply Sorted_snoc_forall.
  - by constructor.
Qed.

Lemma Sorted_snoc_elem_of {A : Type} `{!Transitive R, !Reflexive R}
                          (l : list A) (a b : A) :
  Sorted R (l ++ [a]) → b ∈ (l ++ [a]) → R b a.
Proof.
  intros Hs He. apply Sorted_snoc_forall' in Hs.
  rewrite Forall_forall in Hs. by apply Hs.
Qed.

Lemma Sorted_NoDup {A : Type} `{!Transitive R, !Irreflexive R} (l : list A) :
  Sorted R l → NoDup l.
Proof.
  intros H. apply Sorted_StronglySorted in H; [|auto].
  induction l as [|a l IH]; [constructor|].
  apply NoDup_cons. apply StronglySorted_inv in H as [H1 H2]. split.
  - intros C. rewrite Forall_forall in H2. apply H2 in C.
    by apply irreflexive_eq in C.
  - apply (IH H1).
Qed.

Lemma Sorted_lookup_lt {A : Type} `{!Transitive R} (l : list A)
                           (i j : nat) (a b : A) :
  Sorted R l → l !! i = Some a → l !! j = Some b → i < j → R a b.
Proof.
  revert l j.
  induction i as [|i IH]; destruct l as [|x l]; [done| |done|].
  - intros j Hs Hi Hj Hlt. apply Sorted_StronglySorted in Hs; [|auto].
    simpl in Hi. injection Hi as ->.
    apply StronglySorted_inv in Hs as [Hs H].
    destruct j as [|j]; [done|]. simpl in Hj.
    rewrite Forall_forall in H. apply H.
    by apply (elem_of_list_lookup_2 _ j).
  - intros j Hs Hi Hj Hlt.
    simpl in Hi. apply Sorted_inv in Hs as [Hs H].
    destruct j as [|j]; [done|]. simpl in Hj.
    apply (IH _ _ Hs Hi Hj). lia.
Qed.

(* Time lemmas *)

(* Lemma max_time_singleton t v V :
  max_time t {[t := (v, V)]}.
Proof.
  unfold max_time, no_earlier_time, is_Some. split.
  - rewrite lookup_singleton. eauto.
  - intros t' [x H]. rewrite lookup_singleton_Some in H.
    destruct H as [-> ?]. done.
Qed.

Lemma max_time_insert t v V ζ :
  fresh_max_time ζ t → max_time t (<[t := (v, V)]> ζ).
Proof.
  unfold fresh_max_time, max_time, no_earlier_time.
  intros FMT.
  rewrite lookup_insert. split; auto.
  intros t'. destruct (decide (t' = t)) as [-> | NEQ].
  - rewrite lookup_insert. auto.
  - rewrite lookup_insert_ne; [|auto].
    intros H. apply FMT in H. change (t' ≤ t)%positive. lia.
Qed. *)

(* Atomic lemmas *)

Lemma AtomicPtsTo_exclusive' l γ1 ζ1 md1 γ2 ζ2 md2 V :
  @{V} AtomicPtsTo l γ1 ζ1 md1 ⊢ AtomicPtsTo l γ2 ζ2 md2 -∗ False.
Proof.
  intros. apply view_at_wand_r, AtomicPtsTo_exclusive_obj.
Qed.

(* toHeadHist lemmas *)

Lemma toHeadHist_lookup_Some t0 V0 sVs t v V :
  toHeadHist t0 V0 sVs !! t = Some (v, V) ↔
  (t0 = t ∧ v = #(LitInt NULL) ∧ V = V0) ∨
  ((t0 < t)%positive
    ∧ (t ≤ t0 +p (length sVs))%positive
    ∧ ∃ l, v = #(oloc_to_lit (Some l))
    ∧ sVs !! (Pos.to_nat t - Pos.to_nat t0 - 1)%nat = Some (l, V)).
Proof.
  rewrite lookup_map_seqP_Some.
  rewrite list_lookup_fmap fmap_Some. split.
  - intros (Let0t & [ol V'] & H & H').
    apply Pos.le_lteq in Let0t as [Ltt0t|<-].
    + right. split; [auto|]. simplify_eq.
      rewrite lookup_cons in H.
      destruct (Pos.to_nat t - Pos.to_nat t0)%nat eqn:Heq.
      { assert (t = t0) as ->; [lia|]. inversion Ltt0t. lia. }
      split. 
      * apply lookup_lt_Some in H. rewrite fmap_length in H.
        unfold pos_add_nat. lia.
      * rewrite list_lookup_fmap_Some in H. destruct H as [[l V] [H1 H2]].
        inversion H2; subst. simpl. rewrite Nat.sub_0_r. eauto.
    + left. rewrite lookup_cons in H.
      rewrite Nat.sub_diag in H. inversion H; subst. inversion H'; subst. auto.
  - intros [(->&->&->)|(Ltt0t & Lett0L & l & -> & H)].
    + split; [lia|]. exists (None, V0). split; [|auto].
      rewrite Nat.sub_diag lookup_cons. auto.
    + split; [lia|]. exists (Some l, V). split; [|auto].
      rewrite lookup_cons.
      destruct (Pos.to_nat t - Pos.to_nat t0)%nat eqn:Heq; [lia|].
      rewrite list_lookup_fmap_Some. exists (l, V). simpl in H.
      rewrite Nat.sub_0_r in H. auto.
Qed.

Lemma toHeadHist_lookup_Some' t0 V0 sVs t v V :
  toHeadHist t0 V0 sVs !! t = Some (v, V) →
  (t0 ≤ t)%positive
  ∧ (t ≤ t0 +p (length sVs))%positive
  ∧ ∃ ol, v = #(oloc_to_lit ol)
  ∧ ((None, V0) :: ((λ '(s, V), (Some s, V)) <$> sVs))
    !! (Pos.to_nat t - Pos.to_nat t0)%nat = Some (ol, V).
Proof.
  rewrite toHeadHist_lookup_Some.
  intros [(-> & -> & ->)|(T1 & T2 & l & -> & ?)].
  - split; [done|]. split. { unfold pos_add_nat. lia. }
    exists None. split; [auto|].
    rewrite Nat.sub_diag. simpl. done.
  - split; [lia|]. split; [auto|]. exists (Some l). split; [auto|].
    destruct (Pos.to_nat t - Pos.to_nat t0)%nat eqn:E; [lia|].
    simpl in *. rewrite Nat.sub_0_r in H.
    apply list_lookup_fmap_Some. exists (l, V). done.
Qed.

Lemma toHeadHist_lookup_None t0 V0 sVs t :
  (toHeadHist t0 V0 sVs) !! t = None ↔
  (t < t0)%positive ∨ (t0 +p (length sVs + 1) ≤ t)%positive.
Proof.
  rewrite lookup_map_seqP_None fmap_length.
  simpl. rewrite fmap_length Nat.add_1_r. auto.
Qed.

Lemma toHeadHist_lookup_Some_is_comparable_nullable_loc t0 V0 sVs t v V (on : option loc) :
  toHeadHist t0 V0 sVs !! t = Some (v, V) →
  ∃ vl : lit, v = #vl ∧ lit_comparable (oloc_to_lit on) vl.
Proof.
  rewrite toHeadHist_lookup_Some.
  intros [(_ & -> & _)|(_ & _ & l & -> & _)]; simpl; eexists; split; auto.
  - destruct on; constructor.
  - destruct on, l; constructor.
Qed.

Lemma toHeadHist_insert t0 V0 sVs t l V :
  (Pos.to_nat t - Pos.to_nat t0)%nat = (length sVs + 1)%nat →
  <[t := (#(oloc_to_lit (Some l)), V)]>(toHeadHist t0 V0 sVs) =
  toHeadHist t0 V0 (sVs ++ [(l, V)]).
Proof.
  intros EQ. apply map_eq.
  intros i. case (decide (i = t)) => [->|?].
  - rewrite lookup_insert. symmetry.
    apply toHeadHist_lookup_Some. right.
    split; [lia|]. split; [rewrite /pos_add_nat snoc_length; lia|].
    eexists. split; [auto|]. rewrite EQ.
    replace (length sVs + 1 - 1)%nat with (length sVs); [|lia].
    apply snoc_lookup.
  - rewrite lookup_insert_ne; [|auto].
    destruct (toHeadHist t0 V0 sVs !! i) as [[vi Vi]|] eqn:Eqi; rewrite Eqi; symmetry.
    + apply toHeadHist_lookup_Some in Eqi as [(<- & -> & ->)|(? & Le & l' & -> & H)].
      * apply toHeadHist_lookup_Some. left. auto.
      * apply toHeadHist_lookup_Some. right.
        split; [auto|]. split.
        { rewrite /pos_add_nat snoc_length. unfold pos_add_nat in Le. lia. }
        exists l'. split; [auto|]. apply lookup_app_l_Some. apply H.
    + apply toHeadHist_lookup_None.
      apply toHeadHist_lookup_None in Eqi as [?|Eqi]; [by left|right].
      rewrite app_length /=. move : Eqi.
      rewrite !pos_add_assoc.
      rewrite (_: (t0 +p length sVs +p 1) = t).
      * rewrite pos_add_succ_r_2 pos_add_0_r. lia.
      * rewrite -pos_add_assoc -EQ /pos_add_nat. lia.
Qed.

Lemma toHeadHist_noEarlierTime t0 V0 sVs t :
  no_earlier_time (toHeadHist t0 V0 sVs) t ↔
  (t0 +p (length sVs) ≤ t)%positive.
Proof.
  unfold no_earlier_time, is_Some. split.
  - intros H. apply H.
    destruct (rev_des sVs) as [->|[[l V] [u' ->]]].
    + exists (#0, V0). apply toHeadHist_lookup_Some. left.
      split_and!; auto. simpl. rewrite pos_add_0_r. auto.
    + exists (#l, V). apply toHeadHist_lookup_Some. right.
      rewrite snoc_length.
      split; [rewrite /pos_add_nat; lia|]. split; [done|].
      exists l. split; [auto|].
      replace (Pos.to_nat (t0 +p S (length u')) - Pos.to_nat t0 - 1)%nat
        with (length u').
      { apply snoc_lookup. }
      rewrite /pos_add_nat. lia.
  - intros H t' [[v V] H']. change (t' ≤ t)%positive.
    rewrite toHeadHist_lookup_Some in H'.
    destruct H' as [(<- & -> & ->)|(?&?&?&?&?)].
    + rewrite /pos_add_nat in H. lia.
    + lia.
Qed.

(* toValueHist lemmas *)

Lemma toValueHist_lookup_Some_1 tvVs tv v Vv :
  toValueHist tvVs !! tv = Some (v, Vv) →
  ∃ ol V,
    v = #(oloc_to_lit ol) ∧
    (tv, (ol, V), Vv) ∈ tvVs.
Proof.
  intros H. induction tvVs as [|[[tv' [ol V]] Vv'] tvVs IH]; simpl in H.
  - by apply lookup_empty_Some in H.
  - case (decide (tv' = tv)) as [->|NEQ].
    + rewrite lookup_insert in H. injection H as <- ->.
      exists ol, V. split; [done|constructor].
    + rewrite lookup_insert_ne in H; [|done]. 
      apply IH in H as (ol' & V' & H1 & H2).
      exists ol', V'. split; [done|].
      rewrite elem_of_cons. by right.
Qed.

Lemma toValueHist_lookup_Some tvVs tv v Vv :
  NoDup tvVs.*1.*1 →
    toValueHist tvVs !! tv = Some (v, Vv) ↔
    ∃ ol V,
      v = #(oloc_to_lit ol) ∧
      (tv, (ol, V), Vv) ∈ tvVs.
Proof.
  intros NoDup. split; [apply toValueHist_lookup_Some_1|].
  intros (ol & V & -> & H).
  induction tvVs as [|[[tv' [ol' V']] Vv'] tvVs IH].
  - by apply elem_of_nil in H.
  - apply elem_of_cons in H as [H|H].
    + by rewrite -H /= lookup_insert.
    + simpl. rewrite !fmap_cons NoDup_cons in NoDup.
      destruct NoDup as [H' NoDup].
      rewrite lookup_insert_ne; [apply (IH NoDup H)|].
      intros ->. apply H'. simpl.
      by do 2 apply (elem_of_list_fmap_1 fst) in H.
Qed.

Lemma toValueHist_lookup_Some_2 tvVs tv ol V Vv :
  NoDup tvVs.*1.*1 →
  (tv, (ol, V), Vv) ∈ tvVs →
  toValueHist tvVs !! tv = Some (#(oloc_to_lit ol), Vv).
Proof.
  intros NoDup ElemOf. apply toValueHist_lookup_Some; eauto.
Qed.

Lemma toValueHist_lookup_None tvVs tv :
  toValueHist tvVs !! tv = None ↔ tv ∉ tvVs.*1.*1.
Proof.
  split; intros H.
  - induction tvVs as [|[[tv' [ol V]] Vv] tvVs IH]; simpl in *.
    + apply not_elem_of_nil.
    + case (decide (tv' = tv)) as [->|NEQ].
      * by rewrite lookup_insert in H.
      * rewrite lookup_insert_ne in H; [|done].
        apply not_elem_of_cons. split; [done|apply (IH H)].
  - induction tvVs as [|[[tv' [ol V]] Vv] tvVs IH]; simpl in *.
    + apply lookup_empty.
    + apply not_elem_of_cons in H as [NEQ H].
      rewrite lookup_insert_ne; [|done]. apply (IH H).
Qed.

Lemma toValueHist_app tvVs1 tvVs2 :
  toValueHist (tvVs1 ++ tvVs2) = toValueHist tvVs1 ∪ toValueHist tvVs2.
Proof.
  induction tvVs1 as [|[[tv [v V]] Vv] tvVs IH]; simpl.
  - symmetry. apply map_empty_union.
  - by rewrite IH insert_union_l.
Qed.  

Lemma toValueHist_reverse tvVs :
  NoDup tvVs.*1.*1 →
  toValueHist (reverse (tvVs)) = toValueHist (tvVs).
Proof.
  intros NoDup.
  induction tvVs as [|[[tv [v V]] Vv] tvVs IH]; [done|].
  rewrite !fmap_cons /= in NoDup.
  apply NoDup_cons in NoDup as [H NoDup].
  rewrite reverse_cons toValueHist_app /= (IH NoDup) insert_empty.
  symmetry. apply insert_union_singleton_r.
  by apply toValueHist_lookup_None.
Qed.

Lemma toValueHist_snoc tvVs tv v V Vv :
  tv ∉ tvVs.*1.*1 →
  NoDup tvVs.*1.*1 →
  toValueHist (tvVs ++ [(tv, (v, V), Vv)]) =
    <[tv:=(#(oloc_to_lit v), Vv)]> (toValueHist tvVs).
Proof.
  intros Htv NoDup.
  rewrite -toValueHist_reverse; last first.
  { rewrite !fmap_app /=. by apply NoDup_snoc. }
  by rewrite reverse_snoc /= toValueHist_reverse.
Qed.

Lemma toValueHist_snoc' tvVs tv v V Vv :
  NoDup (tvVs ++ [(tv, (v, V), Vv)]).*1.*1 →
  toValueHist (tvVs ++ [(tv, (v, V), Vv)]) =
    <[tv:=(#(oloc_to_lit v), Vv)]> (toValueHist tvVs).
Proof.
  rewrite !fmap_app /=. intros NoDup.
  apply NoDup_snoc in NoDup as [NoDup H].
  by apply toValueHist_snoc.
Qed.

Lemma toValueHist_insert tvVs tv v V Vv :
  Sorted (<)%positive tvVs.*1.*1 →
  Forall (λ '(_, (_, V), Vv), V ⊑ Vv) tvVs →
  fresh_max_time (toValueHist tvVs) tv →
  V ⊑ Vv →
  Sorted (<)%positive (tvVs ++ [(tv, (v, V), Vv)]).*1.*1 ∧
  Forall (λ '(_, (_, V), Vv), V ⊑ Vv) (tvVs ++ [(tv, (v, V), Vv)]) ∧
  <[tv := (#(oloc_to_lit v), Vv)]> (toValueHist tvVs) =
    toValueHist (tvVs ++ [(tv, (v, V), Vv)]).
Proof.
  intros Htv HSub Time_tv SubVVv.
  apply Sorted_NoDup in Htv as NoDup.
  split_and!.
  - rewrite !fmap_app /=. apply Sorted_snoc. split; [done|].
    destruct (rev_des tvVs) as [->|[F [tvVs' ->]]]; [constructor|].
    destruct F as [[tv' [v' V']] Vv'].
    rewrite !fmap_snoc /=. constructor.
    unfold fresh_max_time in Time_tv. apply Time_tv.
    rewrite toValueHist_snoc'; [|done]. by rewrite lookup_insert.
  - apply Forall_app_2; [done|]. by apply Forall_singleton.
  - apply map_eq. intros t. rewrite toValueHist_snoc; [done| |done].
    unfold fresh_max_time in Time_tv. intros C.
    assert (¬(tv < tv)%positive) as C'; [lia|]. apply C'.
    apply Time_tv.
    apply elem_of_list_fmap_2 in C as [[x ?] [H1 C]].
    apply elem_of_list_fmap_2 in C as [[[? [v' V']] Vv'] [H2 C]].
    simpl in *. subst x. injection H2 as <- ->.
    eexists (_, _). apply toValueHist_lookup_Some; [done|eauto].
Qed.

(* domain lemmas *)

Lemma domain_of_nil_empty {V} :
  domain_of [] (∅ : gmap loc V).
Proof.
  unfold domain_of. intros.
  split; intro Empty.
  - inversion Empty.
  - rewrite lookup_empty in Empty. destruct Empty as [? EQ].
    inversion EQ.
Qed.

Lemma elem_of_domain_neg slist sbvmap slot :
  (slot ∈ slist ↔ is_Some (sbvmap !! slot)) ↔
  (slot ∉ slist ↔ sbvmap !! slot = None).
Proof.
  split; split; unfold not; intros.
  - destruct (sbvmap !! slot); naive_solver.
  - rewrite H H0 in H1. by destruct H1.
  - destruct (sbvmap !! slot); naive_solver.
  - destruct (decide (slot ∈ slist)); auto.
    apply H in n. rewrite n in H0. by destruct H0.
Qed.

Lemma domain_of_snoc slist sbvmap slot :
  domain_of (slist ++ [slot]) sbvmap → slot ∉ slist →
  domain_of slist (delete slot sbvmap).
Proof.
  intros. intros slot'.
  destruct (decide (slot = slot')).
  - subst. apply elem_of_domain_neg. by simpl_map.
  - specialize (H slot'). simpl_map.
    rewrite <- H, elem_of_snoc. naive_solver.
Qed.

Lemma domain_of_insert {V} slist smap slot (st : V) :
  domain_of slist smap →
  domain_of (slist ++ [slot]) (<[slot:=st]> smap).
Proof.
  intros. intros slot'.
  destruct (decide (slot = slot')).
  - subst. simpl_map. rewrite elem_of_snoc. naive_solver.
  - specialize (H slot'). simpl_map.
    rewrite <- H, elem_of_snoc. naive_solver.
Qed.

Lemma domain_of_undelete slist sbvmap slot :
  domain_of slist (delete slot sbvmap) →
  is_Some (sbvmap !! slot) →
  domain_of (slist ++ [slot]) sbvmap.
Proof.
  intros. intros slot'.
  destruct (decide (slot = slot')).
  - subst. rewrite elem_of_snoc. naive_solver.
  - specialize (H slot'). simpl_map.
    rewrite <- H, elem_of_snoc. naive_solver.
Qed.

Lemma domain_of_update {V} slist smap slot (st : V) :
  domain_of slist smap →
  is_Some (smap !! slot) →
  domain_of slist (<[slot:=st]> smap).
Proof.
  intros. intros slot'.
  apply H in H0. destruct (decide (slot = slot')).
  - subst. simpl_map. naive_solver.
  - by simpl_map.
Qed.

(* phys list/map lemmas *)

Lemma phys_list_snoc γsg sVs slot Vh :
  phys_list γsg (sVs ++ [(slot, Vh)]) ⊣⊢ 
  ∃ γn γv,
    ⎡ slot ↪[γsg]□ (γn, γv) ⎤ ∗
    @{Vh} (slot >> slotNext) ro⊒{γn} #(oloc_to_lit (last sVs.*1)) ∗
    phys_list γsg sVs.
Proof.
  unfold phys_list. rewrite reverse_snoc.
  simpl. rewrite fmap_reverse head_reverse. done.
Qed.

Lemma phys_list_prefix γsg sVs sVs' :
  sVs' `prefix_of` sVs → phys_list γsg sVs -∗ phys_list γsg sVs'.
Proof.
  assert (Ha: ∀ sVs sVs',
    sVs' `suffix_of` sVs → phys_list_rec γsg sVs -∗ phys_list_rec γsg sVs');
    last first.
  { unfold phys_list. iIntros (H) "phys".
    rewrite prefix_suffix_reverse in H. by iApply Ha. }
  clear sVs sVs'.
  intros sVs sVs' H. induction sVs as [|[slot V]]; iIntros "phys".
  { apply suffix_nil_inv in H. by subst. }
  destruct sVs'; auto.
  apply suffix_cons_inv in H as [H|H].
  - by rewrite H.
  - iDestruct "phys" as (??) "(◯Msg & Sn⊒ & phys)".
    iApply (IHsVs with "[phys]"); auto.
Qed.

Lemma phys_list_agree γsg sVs sVs' :
  last sVs.*1 = last sVs'.*1 →
  phys_list γsg sVs -∗ phys_list γsg sVs' -∗
  ⌜ sVs.*1 = sVs'.*1 ⌝.
Proof.
  revert sVs'.
  induction sVs as [|[s V] l IHl] using rev_ind; iIntros (sVs' Lhd) "Lphys Lphys'";
    destruct (rev_des sVs') as [|[[s' V'] [l' H']]]; subst; auto.
  { by rewrite !fmap_last last_snoc in Lhd. }
  { by rewrite !fmap_last last_snoc in Lhd. }
  rewrite !fmap_last !last_snoc /= in Lhd. injection Lhd as <-.
  iDestruct (phys_list_snoc with "Lphys") as (??) "(◯Msg & Lhdx & Lphysx)".
  iDestruct (phys_list_snoc with "Lphys'") as (??) "(◯Msg' & Lhdx' & Lphysx')".
  iDestruct (view_at_mono_2 V (V ⊔ V') with "Lhdx") as "Lhdx"; [solve_lat|].
  iDestruct (view_at_mono_2 V' (V ⊔ V') with "Lhdx'") as "Lhdx'"; [solve_lat|].
  iDestruct (ghost_map_elem_agree with "◯Msg ◯Msg'") as %[= <- <-].
  iPoseProof view_at_at as "ROSeen_agree"; [iApply ROSeen_agree|].
  iDestruct (view_at_mono' with "Lhdx ROSeen_agree Lhdx'") as %EQ; [auto|].
  injection EQ as EQ. apply oloc_to_lit_inj in EQ. rewrite !fmap_app /=.
  iDestruct (IHl l' with "[Lphysx] [Lphysx']") as %<-; done.
Qed.

Lemma phys_list_NoDup γsg sVs :
  phys_list γsg sVs -∗ ⌜ NoDup sVs.*1 ⌝.
Proof.
  induction sVs as [|[s V]] using rev_ind; iIntros "#Lphys".
  { iPureIntro. by apply NoDup_nil. }
  iDestruct (phys_list_snoc with "Lphys") as (??) "(_&_& Lphys')".
  iDestruct (IHsVs with "Lphys'") as %LND.
  destruct (decide (s ∈ sVs.*1)); last first.
  { iPureIntro. rewrite fmap_app /=. by apply NoDup_snoc. }

  (* if a ∉ xs, derive contradiction due to cycle *)
  apply elem_of_list_lookup in e as [i Hia].
  iDestruct (phys_list_prefix γsg sVs (take (S i) sVs) with "Lphys'") as
    "#Lphysd". { apply take_prefix. }
  iDestruct (phys_list_agree γsg (sVs ++ [(s, V)]) (take (S i) sVs)
    with "[] []") as "%"; auto.
  { rewrite fmap_app fmap_take take_last; auto.
    rewrite Hia. apply last_snoc. }
  assert (length (sVs ++ [(s, V)]).*1 > length (take (S i) sVs).*1).
  { rewrite fmap_app fmap_take take_length snoc_length. lia. }
  rewrite H in H0; lia.
Qed.

Lemma phys_list_lookup γsg sVs idx slot Vh :
  sVs !! idx = Some (slot, Vh) →
  phys_list γsg sVs -∗
  ∃ γn γv,
    ⎡ slot ↪[γsg]□ (γn, γv) ⎤ ∗
    @{Vh} (slot >> slotNext) ro⊒{γn} #(oloc_to_lit (last (take idx sVs.*1))).
Proof.
  iIntros (HsVs) "Lphys".
  remember (take (S idx) sVs) as sVs' eqn:EQsVs'.
  iDestruct (phys_list_prefix _ _ sVs' with "Lphys") as "Lphys".
  { rewrite EQsVs'. apply take_prefix. }
  unfold phys_list.
  destruct (reverse sVs') as [|[s V1] l] eqn:HsVs'.
  { apply reverse_nil_inv in HsVs'. subst sVs'.
    rewrite (take_S_r _ _ (slot, Vh)) in HsVs'; [|done].
    symmetry in HsVs'. by apply nil_snoc in HsVs'. }
  assert ((reverse sVs') !! 0%nat = Some (s, V1)) as H.
  { by rewrite HsVs'. }
  assert (length sVs' = S idx) as Hlen.
  { subst sVs'. rewrite take_length. apply lookup_lt_Some in HsVs. lia. }
  rewrite reverse_lookup Hlen /= in H; [|lia].
  rewrite Nat.sub_0_r EQsVs' lookup_take in H; [|lia].
  rewrite HsVs in H. injection H as <- <-. simpl.
  iDestruct "Lphys" as (??) "(◯Msg & Sn⊒ & Lphys)".
  replace (head l.*1) with (last (take idx sVs.*1)); [iFrame|].
  rewrite -(reverse_involutive l) -reverse_snoc in HsVs'.
  apply (inj reverse) in HsVs'. rewrite -last_reverse.
  subst sVs'. rewrite (take_S_r _ _ (slot, Vh)) in HsVs'; [|done].
  apply app_inv_tail in HsVs'.
  by rewrite -fmap_take -fmap_reverse !fmap_last HsVs'.
Qed.

(* Lemma phys_map_lookup γsg Vh0 sVs sbvmap stvVmap idx slot Vh V :
  sVs !! idx = Some (slot, Vh) →
  (∃ Vs, Vs ++ [V] = Vh0 :: sVs.*2) →
  phys_map γsg Vh0 sVs sbvmap stvVmap -∗
  ∃ tvVs,
    ⌜ stvVmap !! slot = Some tvVs ∧ sbvmap !! slot = Some tvVs.*1.*2 ∧
      Vh ⊑ V ⌝ ∗
    slot_phys γsg sVs idx slot Vh tvVs.
Proof.
  iIntros (HsVs [Vs HV']) "Mphys".
  iDestruct "Mphys" as "((%Mdom & %Vdom & %Sorted) & Lphys & Ls)".
  iDestruct (big_sepL_lookup with "Ls") as "H"; [done|simpl].
  iDestruct "H" as (tvVs) "[[%Hsbv %HstvV] Sphys]".
  iFrame. iPureIntro. split_and!; [done..|].
  apply (Sorted_snoc_elem_of Vs).
  - by rewrite -HV' in Sorted.
  - rewrite HV'. apply elem_of_cons. right. apply elem_of_list_lookup.
    exists idx. by rewrite list_lookup_fmap HsVs.
Qed. *)

Lemma phys_map_insert γsg γn γv Vh0 sVs sbvmap stvVmap slot Vh tvVs :
  stvVmap !! slot = None →
  TlRel (⊑) Vh (Vh0 :: sVs.*2) →
  ⎡ slot ↪[γsg]□ (γn, γv) ⎤ -∗
  @{Vh} (slot >> slotNext) ro⊒{γn} #(oloc_to_lit (last sVs.*1)) -∗
  slot_phys γsg sVs (length sVs) slot Vh tvVs -∗
  phys_map γsg Vh0 sVs sbvmap stvVmap -∗
  phys_map γsg
           Vh0
           (sVs ++ [(slot, Vh)])
           (<[slot := tvVs.*1.*2]> sbvmap)
           (<[slot := tvVs]> stvVmap).
Proof.
  iIntros (HstvV HVh) "#◯Msg Sn⊒ Sphys Mphys".
  iDestruct "Mphys" as "((%Mdom & %Vdom & %Sorted) & Lphys & Ls)".
  iDestruct "Sphys" as (???????) "(F & ◯Msg' & Sn↦ & Sv⊒ & Sv↦)".
  iDestruct (ghost_map_elem_agree with "◯Msg ◯Msg'") as %[= <- <-].
  iClear "◯Msg'".
  unfold phys_map. iSplit.
  { iPureIntro. rewrite !fmap_app /=. split_and!.
    - by apply domain_of_insert.
    - by apply domain_of_insert.
    - by rewrite app_comm_cons Sorted_snoc. }
  rewrite -(fmap_length fst) take_length_eq.
  iSplitL "Lphys Sn⊒".
  { iApply phys_list_snoc. iFrame. iFrame "◯Msg Sn⊒". }
  iApply big_sepL_snoc. iSplitL "Ls".
  { iApply (big_sepL_mono with "Ls").
    iIntros (i [si Vi] Hi) "H".
    iDestruct "H" as (?) "[[%HstvV' %Hsbv'] Sphys]".
    iDestruct "Sphys" as (???????) "(H & ◯Msg & Sn↦ & Sv⊒ & Sv↦)".
    iFrame. rewrite fmap_app take_app_le; last first.
    { rewrite fmap_length. apply lookup_lt_Some in Hi. lia. }
    iFrame. iPureIntro.
    case (decide (si = slot)) as [->|NEQ].
    - by rewrite HstvV' in HstvV.
    - by rewrite !lookup_insert_ne. }
  iFrame. iFrame "◯Msg". iSplit.
  { iPureIntro. by rewrite !lookup_insert. }
  iExists _. rewrite fmap_app -(fmap_length fst) take_app_length. done.
Qed.

(* ghost slot bag lemmas *)

Lemma ghost_slot_bag_lookup γm γvs γsg slist sbvmap stvVmap vgnlist sgnmap idx slot tvVs :
  slist !! idx = Some slot →
  ghost_slot_bag γm γsg slist sbvmap stvVmap vgnlist sgnmap -∗
  ⎡ mono_list_idx_own γm idx γvs ⎤ -∗
  ⎡ mono_list_auth_own γvs (1/2) tvVs ⎤ -∗
  ⌜ stvVmap !! slot = Some tvVs ∧ sbvmap !! slot = Some tvVs.*1.*2 ⌝.
Proof.
  iIntros (Hsl) "●Mm ◯im ●Lv".
  iDestruct "●Mm" as "((%Mdom & Vdom & %Gdom & %Ldom) & ●Lm & Ls & ●Msg)".
  iDestruct (mono_list_auth_idx_lookup with "●Lm ◯im") as %Hvgnl.
  iDestruct (big_sepL_lookup with "Ls") as (γvs' tvVs')
    "((%Hsbv & %HtvVs &_) & ◯im' & ●Lv')"; [done|].
  iDestruct (mono_list_idx_agree with "◯im ◯im'") as %<-.
  iDestruct (mono_list_auth_own_agree with "●Lv ●Lv'") as %[_ <-].
  done.
Qed.

Lemma ghost_slot_bag_insert γm γvs γsg γn γv slist sbvmap stvVmap vgnlist sgnmap slot tvVs :
  stvVmap !! slot = None ∧ tvVs ≠ [] →
  ⎡ mono_list_auth_own γvs (1/2) tvVs ⎤ -∗
  ghost_slot_bag γm γsg slist sbvmap stvVmap vgnlist sgnmap ==∗
  ⎡ mono_list_idx_own γm (length slist) γvs ⎤ ∗
  ⎡ slot ↪[γsg]□ (γn, γv) ⎤ ∗
  ghost_slot_bag γm
                 γsg
                 (slist ++ [slot])
                 (<[slot := tvVs.*1.*2]> sbvmap)
                 (<[slot := tvVs]> stvVmap)
                 (vgnlist ++ [γvs])
                 (<[slot := (γn, γv)]> sgnmap).
Proof.
  iIntros ((HstvV & NEQtvVs)) "●Lv ●Mm".
  iDestruct "●Mm" as "((%Mdom & %Vdom & %Gdom & %Ldom) & ●Lm & Ls & ●Msg)".
  iMod (mono_list_auth_own_update_app [γvs] with "●Lm") as "[●Lm ◯Lm]".
  iDestruct (mono_list_idx_own_get (length vgnlist) with "◯Lm") as "#◯im".
  { apply snoc_lookup. }
  iClear "◯Lm". rewrite -Ldom.
  iMod (ghost_map_insert_persist slot (γn, γv) with "●Msg") as "[●Msg ◯Msg]".
  { unfold domain_of in *. specialize (Vdom slot). specialize (Gdom slot).
    rewrite Gdom in Vdom. rewrite HstvV in Vdom.
    destruct (sgnmap !! slot); [|auto].
    destruct Vdom as [[? C] _]; [auto|inversion C]. }
  iModIntro. iFrame. rewrite Nat.add_0_r. iFrame "◯im". iSplit.
  { iPureIntro. split_and!; [by apply domain_of_insert..|].
    by rewrite !snoc_length Ldom. }
  rewrite big_sepL_nil !lookup_insert. iSplit; [|done].
  iApply (big_sepL_mono with "Ls").
  iIntros (i s Hsl) "(%&%& [%H %] &?&?)". iFrame. iPureIntro.
  case (decide (s = slot)) as [->|NEQ].
  - rewrite HstvV in H. inversion H.
  - by rewrite !lookup_insert_ne.
Qed.

Lemma ghost_slot_bag_update tvV γm γvs γsg slist sbvmap stvVmap vgnlist sgnmap idx slot tvVs :
  NoDup slist →
  slist !! idx = Some slot →
  sbvmap !! slot = Some tvVs.*1.*2 →
  stvVmap !! slot = Some tvVs →
  ⎡ mono_list_idx_own γm idx γvs ⎤ -∗
  ⎡ mono_list_auth_own γvs (1/2) tvVs ⎤ -∗
  ghost_slot_bag γm γsg slist sbvmap stvVmap vgnlist sgnmap ==∗
  ⎡ mono_list_idx_own γm idx γvs ⎤ ∗
  ⎡ mono_list_auth_own γvs (1/2) (tvVs ++ [tvV]) ⎤ ∗
  ⎡ mono_list_lb_own γvs (tvVs ++ [tvV]) ⎤ ∗
  ghost_slot_bag γm
                 γsg
                 slist
                 (<[slot := (tvVs ++ [tvV]).*1.*2]> sbvmap)
                 (<[slot := (tvVs ++ [tvV])]> stvVmap)
                 vgnlist
                 sgnmap.
Proof.
  iIntros (Hndsl Hsl Hsbv HstvV) "◯im ●Lv ●Mm".
  iDestruct "●Mm" as "((%Mdom & %Vdom & %Gdom & %Ldom) & ●Lm & Ls & ●Msg)".
  iDestruct (big_sepL_delete with "Ls") as "[H Ls]"; [apply Hsl|].
  iDestruct "H" as (??) "(?& ◯im' & ●Lv')".
  iDestruct (mono_list_idx_agree with "◯im ◯im'") as %<-.
  iDestruct (mono_list_auth_own_agree with "●Lv ●Lv'") as %[_ <-].
  iCombine "●Lv ●Lv'" as "●Lv".
  iMod (mono_list_auth_own_update_app [tvV] with "●Lv") as "[●Lv ◯Lv]".
  iDestruct "●Lv" as "[●Lv ●Lv']".
  iModIntro. iFrame. iSplit.
  { iPureIntro. split_and!; [by apply domain_of_update..|done|done]. }
  iApply big_sepL_delete; [done|]. iFrame. iSplit.
  { iPureIntro. split_and!; [apply lookup_insert..|]. symmetry. apply nil_snoc. }
  iApply (big_sepL_mono with "Ls"). iIntros (i s Hsl') "H".
  case_decide; [done|]. iDestruct "H" as (??) "(%&?&?)".
  iFrame. iPureIntro.
  assert (s ≠ slot).
  { intros <-. destruct (NoDup_lookup _ _ _ _ Hndsl Hsl Hsl'). by apply H. }
  by rewrite !lookup_insert_ne.
Qed.

(* lookup spec *)

Lemma Slot_SeenSlot :
  Slot_SeenSlot' Slot SeenSlot.
Proof.
  iIntros (?????) "S".
  iDestruct "S" as (?????????????)
    "(F & ◯Msg & Sv⊒ & ◯im & ●Lv & ◯i & sb⊒)".
  iDestruct "F" as %(?&?&?&?&?).
  iDestruct (AtomicSWriter_AtomicSeen with "Sv⊒") as "sSv⊒".
  iDestruct (mono_list_lb_own_get with "●Lv") as "◯Lv".
  iFrame. repeat iExists _. iPureIntro. split_and!; [done..|].
  by rewrite lookup_insert.
Qed.

Lemma SeenSlotList_SeenSlot :
  SeenSlotList_SeenSlot' SeenSlotList SeenSlot.
Proof.
  iIntros (?????) "%Lkup sSL".
  iDestruct "sSL" as (??????????)
    "((-> & %EqVs & %Hγ' & %EqL) & sb⊒ & Ls & ◯Lm & ◯L)".
  assert (idx < length ssVs)%nat as LeIdx.
  { apply lookup_lt_is_Some. apply mk_is_Some in Lkup.
    rewrite list_lookup_fmap fmap_is_Some in Lkup. done. }
  apply list_lookup_fmap_Some in Lkup as Lkup'.
  destruct Lkup' as [[s V1] [Lkup' H]]. simpl in H. subst s.
  iDestruct (big_sepL_lookup with "Ls") as (??????) "H"; [done|].
  iDestruct "H" as "([%Hsvgn %SubV0Vv0] & ◯Msg & Sn⊒ & Sv⊒ & ◯Lv)".
  iFrame. do 6 iExists _. iExists (length ssVs - 1)%nat.
  iPureIntro. split_and!; try done.
  - simpl. constructor; done.
  - apply Forall_forall. intros [[tv [v V]] Vv] H.
    rewrite elem_of_cons in H. destruct H.
    + by injection H as -> -> -> ->.
    + by apply elem_of_nil in H.
  - clear -LeIdx. lia.
  - replace (length ssVs - 1 + 1)%nat with (length ssVs); [|lia].
    by rewrite lookup_insert.
Qed.

Lemma SlotBag_lookup :
  SlotBag_lookup' Slot SlotBag.
Proof.
  iIntros (???????) "B S".
  iDestruct "B" as (???????????) "((-> & %Hγ) & sb↦ & Mphys & ●Mm & ●L)".
  iDestruct "S" as (?????????????)
    "((%Hγ' & -> &_) & ◯Msg & Sv⊒ & ◯im & ●Lv & ◯i & sb⊒)".
  encode_agree Hγ.
  iDestruct (mono_list_auth_idx_lookup with "●L ◯i") as "%Lkup".
  assert (sVs.*1 !! idx = Some slot); [by rewrite list_lookup_fmap Lkup /=|].
  iSplit; [done|].
  by iDestruct (ghost_slot_bag_lookup with "●Mm ◯im ●Lv") as %[??].
Qed.

Lemma SlotBag_prefix :
  SlotBag_prefix' SlotBag SeenSlotList.
Proof.
  iIntros (?????) "B sSL".
  iDestruct "B" as (???????????) "((-> & %Hγ) & sb↦ & Mphys & ●Mm & ●L)".
  iDestruct "sSL" as (??????????) 
    "((-> & %EqVs & %Hγ' & %EqL) & sb⊒ & Ls & ◯Lm & ◯L)".
  encode_agree Hγ.
  iDestruct (mono_list_auth_lb_valid with "●L ◯L") as %[_ ?].
  iPureIntro. apply fmap_prefix. done.
Qed.

Lemma SlotBag_NoDup :
  SlotBag_NoDup' SlotBag.
Proof.
  iIntros (????) "B".
  iDestruct "B" as (???????????) "((-> & %Hγ) & sb↦ & Mphys & ●Mm & ●L)".
  iDestruct "Mphys" as "(_& Lphys &_)".
  by iDestruct (phys_list_NoDup with "Lphys") as "%".
Qed.

Lemma SlotBag_SeenSlot :
  SlotBag_SeenSlot' SlotBag SeenSlot.
Proof.
  iIntros (???????) "B sS".
  iDestruct "B" as (???????????) "((-> & %Hγ) & sb↦ & Mphys & ●Mm & ●L)".
  iDestruct "sS" as (???????????????)
    "((%Hγ' & -> &_) & ◯Msg & Sv⊒ & ◯im & ◯Lv & ◯i & sb⊒)".
  encode_agree Hγ.
  iDestruct (mono_list_auth_idx_lookup with "●L ◯i") as "%Lkup".
  assert (sVs.*1 !! idx = Some slot) as Hsl. 
  { by rewrite list_lookup_fmap Lkup /=. }
  iSplit; [done|].
  iDestruct "●Mm" as "(_& ●Lm & Ls & Ms & ●Msg)".
  iDestruct (big_sepL_lookup with "Ls") as (??)
    "((_& %Hsbv &_) & ◯im' & ●Lv)"; [done|].
  iDestruct (mono_list_idx_agree with "◯im ◯im'") as %<-.
  iDestruct (mono_list_auth_lb_valid with "●Lv ◯Lv") as %[_ Pf].
  iExists _. iPureIntro. split; [done|]. by do 2 apply fmap_prefix.
Qed.

Lemma SeenSlot_valid :
  SeenSlot_valid' SeenSlot.
Proof.
  iIntros (???????) "sS sS'".
  iDestruct "sS" as (???????????????)
    "((%Hγ & -> &_) &_&_& ◯im & ◯Lv & ◯i &_)".
  iDestruct "sS'" as (???????????????)
    "((%Hγ' & -> &_) &_&_& ◯im' & ◯Lv' & ◯i' &_)".
  encode_agree Hγ.
  iDestruct (mono_list_idx_agree with "◯i ◯i'") as %H.
  inversion H. iSplit; [done|].
  iDestruct (mono_list_idx_agree with "◯im ◯im'") as %<-.
  iDestruct (mono_list_lb_valid with "◯Lv ◯Lv'") as %[|].
  - iPureIntro. left. by do 2 apply fmap_prefix.
  - iPureIntro. right. by do 2 apply fmap_prefix.
Qed.

Lemma SlotBag_snap :
  SlotBag_snap' SlotBag SeenSlot.
Proof.
  iIntros (???????) "%Hsl %Hsbv B".
  iDestruct "B" as (???????????) "((-> & %Hγ) & sb↦ & Mphys & ●Mm & ●L)".
  iDestruct "●Mm" as "(_& ●Lm & Ls & ●Msg)".
  iDestruct (big_sepL_lookup with "Ls") as (??)
    "((%HstvV & %Hsbv' &_) & ◯im & ●Lv)"; [done|].
  rewrite Hsbv in Hsbv'. injection Hsbv' as EQvs.
  iDestruct "Mphys" as "([%Mdom %Sorted] & Lphys & Ls)".

  assert (idx < length sVs)%nat as LeIdx.
  { apply lookup_lt_is_Some. apply mk_is_Some in Hsl.
    rewrite list_lookup_fmap fmap_is_Some in Hsl. done. }
  apply list_lookup_fmap_Some in Hsl as Lkup.
  destruct Lkup as [[s Vh] [Lkup F]]. simpl in F. subst s.
  iDestruct (big_sepL_lookup with "Ls") as "H"; [done|simpl].
  iDestruct "H" as (?) "[[%HstvV' _] Sphys]".
  iDestruct "Sphys" as (???????) "(F & ◯Msg &_&_& Sv↦)".
  iDestruct "F" as %(?&?&?).
  rewrite HstvV in HstvV'. injection HstvV' as <-.
  rewrite !AtomicPtsTo_AtomicSeen.
  iDestruct "sb↦" as "sb⊒". iDestruct "Sv↦" as "Sv⊒".
  assert (∃ v V, last vs = Some (v, V)) as (v & V & EQlvs).
  { destruct (rev_des vs) as [->|([v V] & vs' & ->)].
    - symmetry in EQvs. do 2 apply fmap_nil_inv in EQvs. by subst tvVs.
    - eauto using last_snoc. }
  iDestruct (mono_list_lb_own_get with "●Lv") as "◯Lv".
  iDestruct (mono_list_lb_own_get with "●L") as "◯L".
  iDestruct (mono_list_idx_own_get with "◯L") as "◯i"; [done|].
  iCombine ("●Lm ◯im ◯Msg ◯Lv ◯i") as "H". 
  iDestruct (view_at_intro with "H") as (V'') "[#⊒V'' H]".
  rewrite (view_at_mono_2 Vhb (Vhb ⊔ Vvb ⊔ V'')); [|solve_lat].
  rewrite (view_at_mono_2 Vvb (Vhb ⊔ Vvb ⊔ V'')); [|solve_lat].
  rewrite (view_at_mono_2 V'' (Vhb ⊔ Vvb ⊔ V'')); [|solve_lat].
  iDestruct "H" as "(●Lm & ◯im & ◯Msg & ◯Lv & ◯i)".

  iFrame. repeat iExists _. iPureIntro. split_and!; [done..|].
  eexists (?[v], ?[V]). apply toHeadHist_lookup_Some. right.
  replace (Pos.to_nat (t0 +p (idx + 1)) - Pos.to_nat t0 - 1)%nat
    with idx; last first.
  { unfold pos_add_nat. lia. }
  unfold pos_add_nat. split_and!; [lia..|]. eauto.
Qed.

(* slot acquire specs *)

Lemma phys_map_no_slot_stvVmap γsg Vh0 sVs sbvmap stvVmap slot γ ζ :
  phys_map γsg Vh0 sVs sbvmap stvVmap -∗
  (slot >> slotValue) sw↦{γ} ζ -∗
  ⌜ stvVmap !! slot = None ⌝.
Proof.
  iIntros "Mphys Sv".
  iDestruct "Mphys" as "((_& %Vdom &_) &_& Ls)".
  destruct (stvVmap !! slot) eqn:e; auto.
  unfold domain_of in Vdom. apply mk_is_Some in e. apply Vdom in e.
  apply elem_of_list_lookup in e as [idx Hsl].
  apply list_lookup_fmap_Some in Hsl as Lkup.
  destruct Lkup as [[s Vh] [Lkup F]]. simpl in F. subst s.
  iDestruct (big_sepL_lookup with "Ls") as "H"; [done|simpl].
  iDestruct "H" as (?) "[_ Sphys]".
  iDestruct "Sphys" as (???????) "(_&_&_&_& Sv')".
  iDestruct (AtomicPtsTo_exclusive' with "Sv' Sv") as %[].
Qed.

Lemma slot_bag_new_spec :
  slot_bag_new_spec' IsSlotBag SlotBag SeenSlotList.
Proof.
  iIntros (tid Φ).
  iIntros "_ HΦ".
  wp_lam.
  wp_apply wp_new; [done..|].
  iIntros (slotBag) "(_ & sb↦ & _)".
  rewrite own_loc_na_vec_singleton.
  wp_pures. rewrite shift_0. wp_apply wp_fupd. wp_write.
  iMod (AtomicPtsTo_from_na with "sb↦") as (γhd t0 V0) "(#⊒V0 & sb⊒ & sb↦)".
  iDestruct (AtomicPtsTo_SW_to_CON_1 with "sb↦ sb⊒") as "[sb↦ sb⊒y]".
  iDestruct (view_at_intro_incl with "sb↦ ⊒V0") as (Vb) "(_ & _ & sb↦)".
  iDestruct (AtomicSync_AtomicSeen with "sb⊒y") as "#sb⊒".
  iMod (mono_list_own_alloc (A := gname) []) as (γm) "[●Lm ◯Lm]".
  iMod (mono_list_own_alloc (A := (loc * view)) []) as (γxs) "[●L ◯L]".
  iMod (ghost_map_alloc_empty (V := (gname * gname))) as (γsg) "●Msg".
  remember (encode (γhd, γm, γxs, γsg, t0, V0)) as γ eqn:Hγ.
  iModIntro. iApply "HΦ".
  iSplitL "sb⊒".
  { repeat iExists _. rewrite shift_0. by iFrame "sb⊒". }
  iSplitR "◯Lm ◯L"; last first.
  { do 8 iExists _. iExists [], _. rewrite shift_0.
    iFrame. simpl. rewrite pos_add_0_r. iFrame "sb⊒". iSplit; auto. }
  do 7 iExists _. iExists [], ∅, [], ∅. rewrite shift_0.
  iSplit; [iPureIntro; split_and!; done|].
  iFrame. unfold phys_map, phys_list, phys_list_rec. simpl.
  iPureIntro. split_and!; try done; [| |by constructor|..];
    apply domain_of_nil_empty.
Qed.

Lemma slot_bag_push_slot_loop_spec :
  ∀ γ (slotBag slot : loc) (V : view) tid N,
  (∃ p, (slot >> slotNext) ↦ p) -∗
  (slot >> slotValue) ↦ #NULL -∗
  IsSlotBag γ slotBag -∗
  ⊒V -∗
  <<< ∀ sbvmap slist, ▷ SlotBag γ slotBag sbvmap slist >>>
    slot_bag_push_slot_loop [ #slotBag; #slot ] @ tid; ↑N
  <<< let idx := length slist in
      let sbvmap' := <[slot := [(None, V)]]> sbvmap in
      SlotBag γ slotBag sbvmap' (slist ++ [slot]) ∗
      Slot γ slotBag slot idx [(None, V)] ∗
      ⌜sbvmap !! slot = None⌝,
      RET #☠, emp >>>.
Proof.
  iIntros (??????).
  iLöb as "IH".
  iIntros "[%sp Sn] Sv IsB #⊒V %Φ AU".
  iDestruct "IsB" as (????? V00 ?) "[%Hγ sb⊒]".
  wp_rec. wp_op.

  wp_bind (!ʳˡˣ _)%E.
  iMod "AU" as (sbvmap slist) "[>B [Abort _]]".
  iDestruct "B" as (???????????) "((-> & %Hγ') & sb↦ & Mphys & ●Mm & ●L)".
  encode_agree Hγ.
  iDestruct (monPred_in_bot) as "#⊒∅".
  wp_apply (AtomicSeen_relaxed_read with "[$sb⊒ $sb↦ $⊒∅]"); [done|].
  iIntros (t1 v V1 V1' ζ1) "(([_ %Subζ1] & %Eqζ1t1 & _) & ⊒V1' & _ & sb⊒ & sb↦)".
  iDestruct (view_at_elim with "⊒V1' sb⊒") as "sb⊒".
  iDestruct "sb⊒" as "#sb⊒".
  iMod ("Abort" with "[sb↦ Mphys ●Mm ●L]") as "AU".
  { iNext. iFrame. done. }

  assert (EQ := lookup_weaken _ _ _ _ Eqζ1t1 Subζ1).
  apply toHeadHist_lookup_Some' in EQ as (_ & _ & hd & -> & _).
  
  iModIntro. clear -Hγ. wp_pures. wp_write. clear sp. wp_op.

  wp_bind (casʳᵉˡ(_, _, _))%E.
  iMod (ROPtsTo_from_na with "Sn") as (γn) "Sn↦".
  iDestruct (ROPtsTo_ROSeen with "Sn↦") as "#Sn⊒".
  iMod (AtomicPtsTo_from_na_rel with "⊒V Sv") as
    (γv tv Vv) "(#⊒Vv & SubVVv & Sv⊒ & Sv↦)".
  rewrite view_at_unfold monPred_at_in.
  iDestruct "SubVVv" as %SubVVv.
  iDestruct (AtomicSWriter_AtomicSeen with "Sv⊒") as "#sSv⊒".
  iCombine "Sn↦ Sn⊒ Sv↦ sSv⊒" as "S".
  iDestruct (view_at_intro_incl with "S ⊒V") as (V0) "(#⊒V0 & %SubVV0 & S)".
  iClear "Sn⊒ sSv⊒".
  iMod "AU" as (sbvmap xs) "[>B AU]".
  iDestruct "B" as (???????????) "((-> & %Hγ') & sb↦ & Mphys & ●Mm & ●L)".
  encode_agree Hγ.
  wp_apply (AtomicSeen_CON_CAS _ _ _ _ _ _ _ (oloc_to_lit hd) #slot _ V0
    with "[$sb⊒ $sb↦ $⊒V0]"); [done..| |done|].
  { intros t v NE. rewrite lookup_fmap_Some'.
    intros ([] & <- & ?).
    by eapply toHeadHist_lookup_Some_is_comparable_nullable_loc. }
  iClear "sb⊒".
  iIntros (b t2 v Vr V2 ζ2 ζn) "(F & #⊒V2 & sb⊒ & sb↦ & Case)".
  iDestruct "F" as %([_ Subζ2] & Eqζ2t2 & _ & SubV0V2).

  iDestruct "Case" as "[[F _]|[F1 F2]]".
  { (* fail *)
    iDestruct "F" as %(-> & NEQ & ->).
    iDestruct "AU" as "[Abort _]".
    iDestruct (view_at_elim with "⊒V2 sb⊒") as "sb⊒".
    iDestruct (view_at_elim with "⊒V0 S") as "S".
    iMod ("Abort" with "[sb↦ Mphys ●Mm ●L]") as "AU".
    { iNext. repeat iExists _. by iFrame. }
    
    iModIntro. wp_if.
    wp_apply wp_hist_inv; [done|]. iIntros "#HINV".
    iDestruct "S" as "(Sn↦ &_& Sv↦ &_)".
    iDestruct (ROPtsTo_to_na with "Sn↦") as "Sn".
    iMod (AtomicPtsTo_to_na with "HINV Sv↦") as (tv' ?) "(Sv & %Eqtv' &_)"; [done|].
    rewrite -lookup_fmap map_fmap_singleton /= lookup_singleton_Some in Eqtv'.
    destruct Eqtv' as [<- <-].
    iApply ("IH" with "[Sn] Sv [sb⊒] ⊒V AU"); auto.
    repeat iExists _. by iFrame. }

  (* success *)
  iClear "IH".
  iDestruct "F1" as %[-> ->].
  iDestruct "F2" as (Vw) "[F _]".
  iDestruct "F" as %(EqNone & Eqζn & Eqζ2 & SubVrVw &_&_&_& SubV2Vw).

  assert (EqSome := lookup_weaken _ _ _ _ Eqζ2t2 Subζ2).
  rewrite Eqζn lookup_insert_ne in EqSome; [|clear; lia].
  apply toHeadHist_lookup_Some' in EqSome as (Let0t2 &_& hd' & Eqhd & EqsVs).
  assert (hd' = hd) as ->.
  { clear -Eqhd. destruct hd, hd'; by inversion Eqhd. }
  clear Subζ2 Eqζ2t2 Eqhd.

  assert (EqLength: (Pos.to_nat t2 - Pos.to_nat t0)%nat = length sVs).
  { clear -EqNone Let0t2 EqsVs.
    assert (LtLength := lookup_lt_Some _ _ _ EqsVs).
    apply toHeadHist_lookup_None in EqNone as [?|LE]; [exfalso; lia|].
    apply : (anti_symm (le)).
    - clear -LtLength. rewrite /= fmap_length in LtLength. lia.
    - clear -LE. rewrite /pos_add_nat in LE. lia. }
  rewrite EqLength in EqsVs.
  assert (hd = last sVs.*1 ∧ ∃ l, l ++ [Vr] = V00 :: sVs.*2) as [-> EqVr].
  { clear -EqsVs. subst. destruct (rev_des sVs) as [|[[s V] [sVs' ->]]].
    - subst. inversion EqsVs. split; [auto|]. by exists [].
    - rewrite snoc_length //= fmap_app //= in EqsVs.
      rewrite -(fmap_length (λ '(s, V), (Some s, V))) in EqsVs.
      apply lookup_last_Some_2 in EqsVs. inversion EqsVs. subst.
      rewrite !fmap_app app_comm_cons !last_snoc //=.
      split; [auto|]. by exists (V00 :: sVs'.*2). }
  clear EqNone EqsVs.

  iDestruct "AU" as "[_ Commit]".
  iDestruct (view_at_elim with "⊒V2 sb⊒") as "sb⊒".
  rewrite Eqζn.
  assert (#slot = #(oloc_to_lit (Some slot)))%I as ->; auto.
  rewrite toHeadHist_insert; first last.
  { clear -Let0t2 EqLength. lia. }
  iAssert (⌜ stvVmap !! slot = None ⌝)%I as %HstvV.
  { iDestruct (view_at_elim with "⊒V0 S") as "S".
    iDestruct "S" as "(_&_& Sv↦ &_)".
    by iDestruct (phys_map_no_slot_stvVmap with "Mphys Sv↦") as "%". }
  iDestruct (view_at_mono_2 V0 Vw with "S") as "S"; [solve_lat|].
  iDestruct "S" as "(Sn↦ & Sn⊒ & Sv↦ & #sSv⊒)".
  iDestruct "Mphys" as "((%Mdom & %Vdom & %Sorted) &Lphys & Ls)".
  assert (sbvmap !! slot = None) as Hsbv.
  { clear -HstvV Mdom Vdom.
    unfold domain_of in *. apply eq_None_not_Some.
    intros C. apply Mdom in C. apply Vdom in C as [? C].
    by rewrite HstvV in C. }
  iMod (mono_list_own_alloc [(tv, (None, V), Vv)]) as (γvs) "[●Lv ◯Lv]".
  iDestruct "●Lv" as "[●Lv1 ●Lv2]".
  iMod (ghost_slot_bag_insert _ _ _ γn γv with "●Lv1 ●Mm")
    as "(◯im & #◯Msg & ●Mm)"; [split; [apply HstvV|done]|].
  iMod (mono_list_auth_own_update (sVs ++ [(slot, Vw)]) with "●L")
    as "[●L ◯L]". { unfold prefix. by exists [(slot, Vw)]. }
  iAssert (
    (slotBag >> 0) sn⊒{γhd} {[(t0 +p (length sVs.*1 + 1)) := (#slot, Vw)]}
  )%I with "[sb⊒]" as "sb⊒".
  { iDestruct (AtomicSeen_mono_lookup_singleton with "sb⊒") as "sb⊒"; [|done].
    replace (t0 +p (length sVs.*1 + 1)) with (t2 + 1)%positive; [done|].
    clear -Let0t2 EqLength. rewrite fmap_length. unfold pos_add_nat.
    rewrite -EqLength. lia. }

  iMod ("Commit" with "[-]") as "HΦ".
  { iSplitL "sb↦ ●Mm ●L Lphys Ls Sv↦ Sn↦ Sn⊒".
    - iFrame "sb↦ ●Mm ●L".
      iSplit; [iPureIntro; split_and!; [|done..]|].
      { by rewrite fmap_app. }
      replace [(None, V)] with [(tv, ((None : option loc), V), Vv)].*1.*2;
        [|done].
      iApply (phys_map_insert with
        "[$◯Msg] [$Sn⊒] [$◯Msg Sn↦ $sSv⊒ Sv↦] [$Lphys $Ls]");
        [done|..|done].
      + clear -EqVr SubVrVw. destruct EqVr as [l <-]. by constructor.
      + rewrite -(fmap_length fst) take_length_eq.
        iExists _, _. iFrame.
        iPureIntro. simpl. split_and!; auto.
    - iSplitL; [|auto].
      unfold Slot, tc_opaque. iFrame. iFrame "◯Msg".
      iExists _, _, _. simpl. iFrame.
      iPureIntro. split_and!; auto; [done|].
      rewrite fmap_length. apply lookup_app_1_eq. }

  iModIntro. clear. wp_if. by iApply "HΦ".
Qed.

(* slot specs *)

Lemma slot_bag_acquire_slot_spec :
  slot_bag_acquire_slot_spec' Slot IsSlotBag SlotBag.
Proof.
  iIntros (γ slotBag V tid N DISJN) "IsB #⊒V %Φ AU".
  iDestruct "IsB" as (???????) "[%Hγ #sb⊒]".
  wp_rec.
  
  (* new slot *)
  wp_lam. wp_apply wp_new; [done..|].
  iIntros (slot) "(_ & S & _)".
  rewrite !own_loc_na_vec_cons own_loc_na_vec_nil.
  iDestruct "S" as "(Sn & Sv & _)".
  wp_pures. rewrite !shift_0. wp_write.
  wp_pures. wp_write. wp_let.

  (* push the new slot *)
  wp_bind (slot_bag_push_slot_loop _)%E.
  iApply (slot_bag_push_slot_loop_spec γ with
    "[Sn] [Sv]"); auto.
  { iExists _. by rewrite shift_0. }
  { repeat iExists _. rewrite shift_0. by iFrame "sb⊒". }
  iAuIntro. unfold atomic_acc.
  iMod "AU" as (sbvmap xs) "[B AU]". iModIntro.
  iExists sbvmap, xs. iFrame.
  iSplit.
  - (* abort *)
    iDestruct "AU" as "[Abort _]".
    iIntros "B". iMod ("Abort" with "B") as "AU".
    iModIntro. iFrame.
  - (* commit *)
    iDestruct "AU" as "[_ Commit]".
    iIntros "[B [S %]]".
    iMod ("Commit" with "[B S]") as "HΦ".
    { iSplitL "B"; iFrame; auto. }
    iModIntro. iIntros "_". wp_pures. by iApply "HΦ".
Qed.

Lemma slot_set_spec :
  slot_set_spec' Slot SlotBag.
Proof.
  iIntros (γ slotBag slot idx vs V v tid N DISJN) ">S #⊒V %Φ AU".
  wp_lam. wp_op.
  iMod "AU" as (sbvmap slist) "[>B [_ Commit]]".
  iDestruct "S" as (?????????? V0 v0 ?)
    "(F & #◯Msg & Sv⊒ & ◯im & ●Lv & ◯i & sb⊒)".
  iDestruct "F" as %(Hγ & -> &_& Htv & HSub).
  iDestruct "B" as (???????????) "((-> & %Hγ') & sb↦ & Mphys & ●Mm & ●L)".
  iDestruct "Mphys" as "((%Mdom & %Vdom & %Sorted) & Lphys & Ls)".
  encode_agree Hγ.
  iDestruct (mono_list_auth_idx_lookup with "●L ◯i") as %HsVs.
  assert (sVs.*1 !! idx = Some slot) as Hsl.
  { by rewrite list_lookup_fmap HsVs /=. }
  iDestruct (ghost_slot_bag_lookup with "●Mm ◯im ●Lv") as %[HstvV Hsbv]; [done|].
  iDestruct (phys_list_NoDup with "Lphys") as %NoDup.

  iDestruct (big_sepL_lookup_acc_impl with "Ls") as "[H Ls]"; [done|simpl].
  iDestruct "H" as (?) "[[%HstvV' _] Sphys]".
  iDestruct "Sphys" as (?? tv00 V00 Vv00 ??) "(F & ◯Msg' & Sn↦ & sSv⊒ & Sv↦)".
  iDestruct "F" as %(EQhtvVs &_).
  iDestruct (ghost_map_elem_agree with "◯Msg ◯Msg'") as %[= <- <-].
  rewrite HstvV in HstvV'. injection HstvV' as <-.
  iClear "◯Msg'".

  wp_apply (AtomicSWriter_release_write _ _ _ _ _ _ #(oloc_to_lit v) True
    with "[$Sv⊒ $Sv↦ $⊒V]"); [done..|].
  iIntros (tv Vv) "((%Time_tv & %SubVVv &_) & #⊒Vv & [_ Sv⊒] & Sv↦)".
  
  iMod (ghost_slot_bag_update (tv, (v, V), Vv) with "◯im ●Lv ●Mm")
    as "(◯im & ●Lv & ◯Lv & ●Mm)"; [done..|].
  rewrite !fmap_app /=.
  iDestruct (view_at_elim with "⊒Vv Sv⊒") as "Sv⊒".
  destruct (toValueHist_insert _ _ v _ _ Htv HSub Time_tv SubVVv) as
    (Htv' & HSub' & ->).

  (* commit *)
  iMod ("Commit" with "[-]") as "HΦ".
  { iSplit; [done|].
    unfold Slot, tc_opaque. iFrame. iFrame "◯Msg".
    iSplit; last first.
    { repeat iExists _. iPureIntro. split_and!; try done.
      - by rewrite !fmap_app /=.
      - apply last_snoc. }
    iSplit; [done|].
    iSplit; [iPureIntro; auto using domain_of_update|].
    iApply "Ls".
    - clear -Hsl NoDup. iModIntro. iIntros (i [si Vi] Hsi NEQi) "H".
      iDestruct "H" as (?) "[[%HstvV %Hsbv] Sphys]".
      iDestruct "Sphys" as (???????) "(F & ◯Msg' & Sn↦ & sSv⊒ & Sv↦)".
      iFrame. iPureIntro. assert (slot ≠ si) as NEQsi.
      { intros <-. apply NEQi.
        apply (NoDup_lookup sVs.*1 _ _ slot); [done| |done].
        by rewrite list_lookup_fmap Hsi. }
      by rewrite !lookup_insert_ne.
    - iClear "◯Lv". iFrame "◯Msg Sn↦". iFrame. iSplit.
      { by rewrite !lookup_insert !fmap_app /=. }
      iExists _. iPureIntro. split_and!; [|done..].
      by rewrite head_snoc EQhtvVs. }

  iModIntro. by iApply "HΦ".
Qed.

Lemma slot_unset_spec :
  slot_unset_spec' Slot SlotBag.
Proof.
  iIntros (γ slotBag slot idx vs V tid N DISJN) ">S #⊒V %Φ AU".
  wp_lam. wp_op.
  iMod "AU" as (sbvmap slist) "[>B [_ Commit]]".
  iDestruct "S" as (?????????? V0 v0 ?)
    "(F & #◯Msg & Sv⊒ & ◯im & ●Lv & ◯i & sb⊒)".
  iDestruct "F" as %(Hγ & -> &_& Htv & HSub).
  iDestruct "B" as (???????????) "((-> & %Hγ') & sb↦ & Mphys & ●Mm & ●L)".
  iDestruct "Mphys" as "((%Mdom & %Vdom & %Sorted) & Lphys & Ls)".
  encode_agree Hγ.
  iDestruct (mono_list_auth_idx_lookup with "●L ◯i") as %HsVs.
  assert (sVs.*1 !! idx = Some slot) as Hsl.
  { by rewrite list_lookup_fmap HsVs /=. }
  iDestruct (ghost_slot_bag_lookup with "●Mm ◯im ●Lv") as %[HstvV Hsbv]; [done|].
  iDestruct (phys_list_NoDup with "Lphys") as %NoDup.

  iDestruct (big_sepL_lookup_acc_impl with "Ls") as "[H Ls]"; [done|simpl].
  iDestruct "H" as (?) "[[%HstvV' _] Sphys]".
  iDestruct "Sphys" as (?? tv00 V00 Vv00 ??) "(F & ◯Msg' & Sn↦ & sSv⊒ & Sv↦)".
  iDestruct "F" as %(EQhtvVs &_).
  iDestruct (ghost_map_elem_agree with "◯Msg ◯Msg'") as %[= <- <-].
  rewrite HstvV in HstvV'. injection HstvV' as <-.
  iClear "◯Msg'".

  wp_apply (AtomicSWriter_release_write _ _ _ _ _ _ #0 True
    with "[$Sv⊒ $Sv↦ $⊒V]"); [done..|].
  iIntros (tv Vv) "((%Time_tv & %SubVVv &_) & #⊒Vv & [_ Sv⊒] & Sv↦)".
  
  iMod (ghost_slot_bag_update (tv, (None, V), Vv) with "◯im ●Lv ●Mm")
    as "(◯im & ●Lv & ◯Lv & ●Mm)"; [done..|].
  rewrite !fmap_app /=.
  iDestruct (view_at_elim with "⊒Vv Sv⊒") as "Sv⊒".
  replace #0 with #(oloc_to_lit None); [|done].
  destruct (toValueHist_insert _ _ None _ _ Htv HSub Time_tv SubVVv) as
    (Htv' & HSub' & ->).

  (* commit *)
  iMod ("Commit" with "[-]") as "HΦ".
  { iSplit; [done|].
    unfold Slot, tc_opaque. iFrame. iFrame "◯Msg".
    iSplit; last first.
    { repeat iExists _. iPureIntro. split_and!; try done.
      - by rewrite !fmap_app /=.
      - apply last_snoc. }
    iSplit; [done|].
    iSplit; [iPureIntro; auto using domain_of_update|].
    iApply "Ls".
    - clear -Hsl NoDup. iModIntro. iIntros (i [si Vi] Hsi NEQi) "H".
      iDestruct "H" as (?) "[[%HstvV %Hsbv] Sphys]".
      iDestruct "Sphys" as (???????) "(F & ◯Msg' & Sn↦ & sSv⊒ & Sv↦)".
      iFrame. iPureIntro. assert (slot ≠ si) as NEQsi.
      { intros <-. apply NEQi.
        apply (NoDup_lookup sVs.*1 _ _ slot); [done| |done].
        by rewrite list_lookup_fmap Hsi. }
      by rewrite !lookup_insert_ne.
    - iClear "◯Lv". iFrame "◯Msg Sn↦". iFrame. iSplit.
      { by rewrite !lookup_insert !fmap_app /=. }
      iExists _. iPureIntro. split_and!; [|done..].
      by rewrite head_snoc EQhtvVs. }

  iModIntro. by iApply "HΦ".
Qed.

(* snapshot specs *)

Lemma slot_bag_read_head_spec :
  slot_bag_read_head_spec' IsSlotBag SlotBag SeenSlotList SeenSlot.
Proof.
  iIntros (obs γ slotBag sbvmap slist tid E Sub Φ) "(B & IsB & Obs) HΦ".
  iDestruct "B" as (???????????) "((-> & %Hγ) & sb↦ & Mphys & ●Mm & ●L)".
  iDestruct "Mphys" as "((%Mdom & %Vdom & %Sorted) & Lphys & Ls)".
  iDestruct "IsB" as (???????) "(%Hγ' & sb⊒)".
  encode_agree Hγ.

  iDestruct (monPred_in_bot) as "#⊒∅".
  iAssert (
    {{{ match obs with
        | Some idx =>
            ∃ (slot : loc) vs, SeenSlot γ slotBag slot idx vs
        | None => emp
        end ∗
        (slotBag >> 0) sn⊒{γhd} ζ0 ∗
        @{Vhb} (slotBag >> 0) at↦{γhd} toHeadHist t0 Vh0 sVs }}}
      !ᵃᶜ#(slotBag >> 0) @ tid; E
    {{{ (t : positive) (v : val) (V V' : view) (ζ : absHist), RET v;
        ⌜ ζ ⊆ toHeadHist t0 Vh0 sVs ∧ ζ !! t = Some (v, V) ∧ V ⊑ V' ∧
          match obs with
          | Some idx => (t0 +p (idx + 1) ≤ t)%positive
          | None => True 
          end ⌝ ∗
        ⊒V' ∗
        @{V'} (slotBag >> 0) sn⊒{γhd} ζ ∗
        @{Vhb ⊔ V'} (slotBag >> 0) at↦{γhd} toHeadHist t0 Vh0 sVs }}}
  )%I as "ACQ_READ". {
    iIntros (Φ') "!> (Obs & sb⊒ & sb↦) HΦ'".
    destruct obs as [idx|].
    - iDestruct "Obs" as (slot vs) "sS".
      iClear "sb⊒".
      iDestruct "sS" as (????????????? ζ1 ?) "(F &_&_&_&_&_& sb⊒)".
      iDestruct "F" as %(Hγ' &_&_&_&_& LeIdx & Eqζ1).
      encode_agree Hγ. clear -Sub LeIdx Eqζ1.
      wp_apply (AtomicSeen_acquire_read with "[$sb⊒ $sb↦ $⊒∅]"); [done|].
      iIntros (t v V V' ζ) "(F & ⊒V' & sb⊒ & sb↦)".
      iDestruct "F" as %([_ SubζH] & Eqζt & Timeζ1t & SubEVV').
      iApply "HΦ'". iFrame. iPureIntro. split_and!; [done..|solve_lat|].
      unfold no_earlier_time in Timeζ1t.
      apply Timeζ1t in Eqζ1. apply Pos.le_trans with (m := (t0 +p (idx' + 1))).
      + unfold pos_add_nat. lia.
      + by change (t0 +p (idx' + 1) ⊑ t).
    - wp_apply (AtomicSeen_acquire_read with "[$sb⊒ $sb↦ $⊒∅]"); [done|].
      iIntros (t v V V' ζ) "(%F & ⊒V' & sb⊒ & sb↦)".
      destruct F as ([_ SubζH] & Eqζt & Timeζ1t & SubEVV').
      iApply "HΦ'". iFrame. iPureIntro. split_and!; [done..|solve_lat|done].
  }

  wp_apply ("ACQ_READ" with "[$Obs $sb⊒ $sb↦]").
  iClear "ACQ_READ".
  iIntros (t v V V' ζ) "(%F & #⊒V' & sb⊒ & sb↦)".
  destruct F as (SubζH & Eqζt & SubVV' & Obs).

  remember (take (Pos.to_nat t - Pos.to_nat t0)%nat sVs) as ssVs eqn:EQssVs.
  assert (v = #(oloc_to_lit (last ssVs.*1)) ∧
          (∃ Vs, Vs ++ [V] = Vh0 :: ssVs.*2)) as (-> & [Vs HVsV]).
  { assert (EqHt := lookup_weaken _ _ _ _ Eqζt SubζH).
    apply toHeadHist_lookup_Some in EqHt
      as [(<- & -> & ->)|(Let0t & Lett0L & ol & -> & EqsVs)].
  - rewrite Nat.sub_diag /take in EQssVs. subst ssVs.
    split; [done|simpl; by exists []].
  - subst ssVs. rewrite fmap_last fmap_take.
    replace (Pos.to_nat t - Pos.to_nat t0)%nat
      with (S (Pos.to_nat t - Pos.to_nat t0 - 1)); [|lia].
    split.
    + rewrite take_last; last first.
      { unfold is_Some. eexists. rewrite EqsVs. done. }
      rewrite EqsVs. done.
    + exists (Vh0 :: take (Pos.to_nat t - Pos.to_nat t0 - 1) sVs.*2).
      rewrite -app_comm_cons -take_S_r; [done|].
      apply list_lookup_fmap_Some. eauto. }

  assert ((t0 ≤ t)%positive ∧ (t ≤ t0 +p length sVs)%positive)
    as (Let0t & Lett0L).
  { assert (EqHt := lookup_weaken _ _ _ _ Eqζt SubζH).
    by apply toHeadHist_lookup_Some' in EqHt as (?&?&?). }
  assert (ssVs `prefix_of` sVs) as Pf.
  { subst ssVs. apply take_prefix. }
  assert (ssVs.*1 `prefix_of` sVs.*1) as Pf1.
  { by apply fmap_prefix. }

  iDestruct "●Mm" as "((_&_& %Gdom & %Ldom) & ●Lm & Ls' & ●Msg)".
  remember (take (length ssVs) vgnlist) as svgnlist eqn:EQsvgnlist.
  assert (svgnlist `prefix_of` vgnlist) as Pf2.
  { subst svgnlist. apply take_prefix. }

  iDestruct (mono_list_lb_own_get with "●L") as "#◯L'".
  iDestruct (mono_list_lb_own_le with "◯L'") as "◯L"; [apply Pf|].
  iDestruct (mono_list_lb_own_get with "●Lm") as "#◯Lm'".
  iDestruct (mono_list_lb_own_le with "◯Lm'") as "◯Lm"; [apply Pf2|].
  iClear "◯L' ◯Lm'".

  iAssert (
    (slotBag >> 0)
      sn⊒{γhd}
      {[(t0 +p (length ssVs)) := (#(oloc_to_lit (last ssVs.*1)), V)]}
  )%I with "[sb⊒]" as "sb⊒".
  { iDestruct (view_at_elim with "⊒V' sb⊒") as "sb⊒".
    iDestruct (AtomicSeen_mono_lookup_singleton with "sb⊒") as "sb⊒"; [|done].
    replace (t0 +p length ssVs) with t; [done|].
    subst ssVs. clear -Let0t Lett0L. rewrite take_length.
    unfold pos_add_nat in *. lia. }

  iAssert (
    [∗ list] idx ↦ slot ∈ ssVs.*1, ∃ γvs γn γv tv0 V0 Vv0,
      ⌜ svgnlist !! idx = Some γvs ∧ V0 ⊑ Vv0 ⌝ ∗
      ⎡ slot ↪[γsg]□ (γn, γv) ⎤ ∗
      (slot >> slotNext) ro⊒{γn} #(oloc_to_lit (last (take idx ssVs.*1))) ∗
      (slot >> slotValue) sn⊒{γv} toValueHist [(tv0, (None, V0), Vv0)] ∗
      ⎡ mono_list_lb_own γvs [(tv0, (None, V0), Vv0)] ⎤
  )%I as "#Ls''".
  { iClear "●Msg ●L HΦ sb↦ sb⊒".
    clear -Mdom Vdom Sorted SubVV' HVsV Pf Pf1 Ldom EQsvgnlist Pf2.
    iApply big_sepL_forall. iIntros (idx slot) "%Hssl".
    apply (prefix_lookup_Some _ sVs.*1) in Hssl as Hsl; [|done].
    iDestruct (big_sepL_lookup with "Ls'") as (??)
      "((%HstvV & %Hsbv &_) & ◯im & ●Lv)"; [done|].
    iDestruct (mono_list_auth_idx_lookup with "●Lm ◯im") as "%Hvgnl".
    assert (svgnlist !! idx = Some γvs) as Hsvgnl.
    { rewrite (prefix_lookup_lt _ vgnlist); [done| |done].
      rewrite EQsvgnlist take_length -Ldom.
      apply lookup_lt_Some in Hssl. rewrite fmap_length in Hssl.
      apply lookup_lt_Some in Hsl. lia. }
    apply list_lookup_fmap_Some in Hsl as Lkup.
    destruct Lkup as [[s Vh] [HsVs F]]. simpl in F. subst s.
    assert (Vh ⊑ V) as SubVhV.
    { apply (Sorted_snoc_elem_of Vs).
      - rewrite HVsV. apply (Sorted_prefix (Vh0 :: sVs.*2)); [|done].
        apply prefix_cons. by apply fmap_prefix.
      - rewrite HVsV. apply elem_of_cons. right. apply elem_of_list_lookup.
        exists idx. rewrite list_lookup_fmap.
        rewrite (prefix_lookup_lt _ sVs); [by rewrite HsVs| |done].
        apply lookup_lt_Some in Hssl. by rewrite fmap_length in Hssl. }
    iDestruct (big_sepL_lookup with "Ls") as "H"; [done|].
    iDestruct "H" as (?) "[[%HstvV' _] Sphys]".
    iDestruct "Sphys" as (???????) "(F & ◯Msg & Sn↦ & Sv⊒ &_)".
    iDestruct "F" as %(EQhtvVs &_& HSub).
    rewrite HstvV in HstvV'. injection HstvV' as <-.
    assert ([(tv0, (None, V0), Vv0)] `prefix_of` tvVs) as Pf3.
    { apply head_Some in EQhtvVs as [tvVs' EQhtvVs]. by exists tvVs'. }
    assert (V0 ⊑ Vv0) as SubV0Vv0.
    { apply head_Some_elem_of in EQhtvVs. rewrite Forall_forall in HSub.
      by apply HSub in EQhtvVs. }
    iDestruct (mono_list_lb_own_get with "●Lv") as "◯Lv".
    iDestruct (mono_list_lb_own_le with "◯Lv") as "◯Lv"; [done|].
    iDestruct (monPred_in_mono V' Vh with "⊒V'") as "#⊒Vh".
    { simpl. solve_lat. }
    iDestruct (phys_list_lookup with "Lphys") as (??)
      "[◯Msg' Sn⊒]"; [done|].
    iDestruct (ghost_map_elem_agree with "◯Msg ◯Msg'") as %[= <- <-].
    iClear "◯Msg'".
    iDestruct (view_at_elim with "⊒Vh Sn⊒") as "Sn⊒".
    iDestruct (view_at_elim with "⊒Vh Sv⊒") as "Sv⊒".
    assert (idx < length ssVs.*1)%nat as LtIdx.
    { by apply lookup_lt_is_Some_1. }
    assert (take idx sVs.*1 = take idx ssVs.*1) as ->.
    { destruct Pf1 as [k ->]. apply take_app_le. lia. }
    by iFrame. }
  
  iApply "HΦ". iSplit; [iSplit; [done|]|].
  { destruct obs as [idx|]; [|done]. iPureIntro.
    subst ssVs. clear -Obs Let0t Lett0L. rewrite fmap_length take_length.
    unfold pos_add_nat in *. lia. }
  iFrame. iFrame "◯L ◯Lm Ls''". iSplit; [done|].
  repeat iExists _. iPureIntro. split_and!; [done..|].
  rewrite EQsvgnlist take_length -Ldom !fmap_length.
  apply prefix_length in Pf. lia.
Qed.

Lemma slot_read_value_spec :
  slot_read_value_spec' SlotBag SeenSlot.
Proof.
  iIntros (γ sbvmap slist slotBag slot idx svs tid E Sub Φ) "[B sS] HΦ".
  iDestruct "B" as (???????????) "((-> & %Hγ) & sb↦ & Mphys & ●Mm & ●L)".
  iDestruct "Mphys" as "((%Mdom & %Vdom & %Sorted) & Lphys & Ls)".
  iDestruct "sS" as (?????????? V0 v0 ???)
    "(F & #◯Msg & Sv⊒ & ◯im & ◯Lv & ◯i & sb⊒)".
  iDestruct "F" as %(Hγ' & -> &_).
  encode_agree Hγ.
  iDestruct (mono_list_auth_idx_lookup with "●L ◯i") as %HsVs.
  iDestruct (big_sepL_lookup_acc with "Ls") as "[H Ls]"; [done|simpl].
  iDestruct "H" as (?) "[[%HstvV %Hsbv] Sphys]".
  iDestruct "Sphys" as (?? tv00 V00 Vv00 ??)
    "(F & ◯Msg' & Sn↦ & Sv⊒' & Sv↦)".
  iDestruct "F" as %(EQhtvVs & Htv & HSub).
  iDestruct (ghost_map_elem_agree with "◯Msg ◯Msg'") as %[= <- <-].
  iClear "◯Msg'".

  iDestruct (monPred_in_bot) as "#⊒∅".
  wp_apply (AtomicSeen_acquire_read with "[$Sv⊒ $Sv↦ $⊒∅]"); [done|].
  iIntros (tv v' Vv V' ζv') "(F & #⊒V' & Sv⊒ & Sv↦)".
  iDestruct "F" as %([_ Subζv'ζv] & Eqζv' & Time_tv & SubEVvV').
  assert (Vv ⊑ V') as SubVvV'; [solve_lat|]. clear SubEVvV'.

  iDestruct ("Ls" with "[$◯Msg $Sn↦ $Sv⊒' $Sv↦]") as "Ls".
  { iSplit; [done|]. by iExists _. }
  assert (EqH := lookup_weaken _ _ _ _ Eqζv' Subζv'ζv).
  apply toValueHist_lookup_Some_1 in EqH as (v & V & -> & ElemOf).
  iAssert (⌜ stvVs `prefix_of` tvVs ⌝)%I as %Pf.
  { iDestruct "●Mm" as "(_&_& Ls' &_)".
    iDestruct (big_sepL_lookup with "Ls'") as (??)
      "([%HstvV' _] & ◯im' & ●Lv)".
    { apply list_lookup_fmap_Some. eauto. }
    rewrite HstvV in HstvV'. injection HstvV' as <-.
    iDestruct (mono_list_idx_agree with "◯im ◯im'") as %<-.
    by iDestruct (mono_list_auth_lb_valid with "●Lv ◯Lv") as %[_ ?]. }
  assert (V ⊑ Vv) as SubVVv.
  { rewrite Forall_forall in HSub. by apply HSub in ElemOf. }
  iDestruct (monPred_in_mono V' V with "⊒V'") as "#⊒V";
    [simpl; solve_lat|].
  apply elem_of_list_lookup_1 in ElemOf as [i Lkup].

  iApply "HΦ". iFrame. iFrame "⊒V". iSplit; iPureIntro; last first.
  { split_and!; done. }
  split; [done|]. split.
  { apply list_lookup_fmap_Some. eexists (_, (_, _)). split; [|auto].
    apply list_lookup_fmap_Some. eauto. }

  clear -Htv Time_tv Lkup Pf. apply Sorted_NoDup in Htv as NoDup.
  rewrite !fmap_length. unfold no_earlier_time in Time_tv.
  case (Z_le_gt_dec (length stvVs - 1) i) as [H|C]; [done|exfalso].
  assert (length stvVs - 1 < length stvVs)%nat as H; [lia|].
  apply lookup_lt_is_Some_2 in H as [[[tv' [v' V']] Vv'] H].
  apply elem_of_list_lookup_2 in H as H'.
  apply toValueHist_lookup_Some_2 in H'; last first.
  { destruct Pf as [k ->]. rewrite !fmap_app NoDup_app in NoDup.
    by destruct NoDup as [??]. }
  apply mk_is_Some in H'. apply Time_tv in H'.
  apply (prefix_lookup_Some _ tvVs) in H; [|done].
  apply (Sorted_lookup_lt _ i (length stvVs - 1) tv tv') in Htv.
  - replace (tv' ⊑ tv) with (tv' ≤ tv)%positive in H'; [lia|done].
  - apply list_lookup_fmap_Some. eexists (_, (_, _)). split; [|auto].
    apply list_lookup_fmap_Some. eauto.
  - apply list_lookup_fmap_Some. eexists (_, (_, _)). split; [|auto].
    apply list_lookup_fmap_Some. eauto.
  - lia.
Qed.

Lemma slot_read_next_spec :
  slot_read_next_spec' SlotBag SeenSlotList.
Proof.
  iIntros (γ sbvmap slist sslist slotBag slot idx tid E Sub Hssl Φ)
    "[B sSL] HΦ".
  iDestruct (SlotBag_prefix with "B sSL") as %Pf.
  iDestruct "B" as (???????????) "((-> & %Hγ) & sb↦ & Mphys & ●Mm & ●L)".
  iDestruct "sSL" as (?????? Vh' ???) "((-> &_& %Hγ' &_) &_& Ls' &_)".
  encode_agree Hγ.
  
  iDestruct "Mphys" as "(HMphys & Lphys & Ls)".
  apply (prefix_lookup_Some _ sVs.*1) in Hssl as Hsl; [|done].
  apply list_lookup_fmap_Some in Hsl as [[s Vh] [HsVs H]].
  simpl in H. subst s.
  iDestruct (big_sepL_lookup_acc with "Ls") as "[H Ls]"; [done|simpl].
  iDestruct "H" as (?) "[H1 Sphys]".
  iDestruct "Sphys" as (???????) "(H2 & ◯Msg & Sn↦ & sSv⊒ & Sv↦)".
  iDestruct (big_sepL_lookup with "Ls'") as (??????)
    "(_& ◯Msg' & Sn⊒ &_)"; [done|].
  iDestruct (ghost_map_elem_agree with "◯Msg ◯Msg'") as %[= <- <-].
  iClear "◯Msg'".

  iDestruct (monPred_in_bot) as "#⊒∅".
  wp_apply (ROSeen_read_non_atomic with "[$Sn⊒ $Sn↦ $⊒∅]"); [done|].
  iIntros (V) "([<- _]& #⊒V & Sn↦)".

  replace ((Vh ⊔ Vn) ⊔ V) with (Vh ⊔ (Vn ⊔ V)); [|solve_lat].
  iDestruct ("Ls" with "[$H1 $H2 $◯Msg $Sn↦ $sSv⊒ $Sv↦]") as "Ls".

  iApply "HΦ". by iFrame.
Qed.

(* Lemma seq_bag_new_spec :
  seq_bag_new_spec'  SeqBag.
Proof.
  iIntros (tid Φ _) "HΦ".
  wp_lam. wp_apply wp_new; [done..|].
  iIntros (seqBag) "(_ & SBhd & _)".
  rewrite own_loc_na_vec_singleton.
  wp_pures. rewrite shift_0. wp_write.
  iApply "HΦ".
  iExists _. rewrite shift_0.
  by iFrame.
Qed.

Lemma seq_bag_add_spec :
  seq_bag_add_spec' SeqBag.
Proof.
  iIntros (seqBag vs v tid Φ) "SB HΦ".
  iDestruct "SB" as (hd) "(SBhd & SBphys)".
  wp_lam. wp_op. wp_read. wp_let.
  wp_apply wp_new; [done..|].
  iIntros (seqNode) "(_ & N & _)".
  rewrite !own_loc_na_vec_cons own_loc_na_vec_nil.
  iDestruct "N" as "(Nnxt & Nv & _)".
  wp_pures. rewrite !shift_0. wp_write. wp_op. wp_write.
  wp_op. rewrite shift_0. wp_write.
  iApply "HΦ".
  iExists seqNode. iFrame. rewrite !shift_0. by iFrame.
Qed.

Lemma seq_bag_contains_loop_spec :
  ∀ hd vs (v : option loc) E,
  {{{ seq_bag_list hd vs }}}
    seq_bag_contains_loop #hd #(oloc_to_lit v) @ E
  {{{ RET #(bool_decide (v ∈ vs));
      seq_bag_list hd vs }}}.
Proof.
  iIntros (hd vs v E Φ) "SBphys HΦ".
  iLöb as "IH" forall (hd vs).
  wp_rec. wp_pures.
  destruct vs as [|b vs].
  { (* search fail *)
    simpl. iDestruct "SBphys" as %->. wp_pures.
    by iApply "HΦ". }
  simpl. iDestruct "SBphys" as (l hd') "(% & SBv & SBnxt & SBphys')".
  subst. wp_pures. wp_load.

  wp_pures.

  destruct (decide (b = v)); subst.
  { (* search success *)
    rewrite bool_decide_eq_true_2; last first.
    { apply elem_of_cons; by left. }
    wp_pures. destruct v as [v|].
    - wp_pures. rewrite bool_decide_eq_true_2; auto; wp_pures.
      iModIntro. iApply "HΦ". by repeat (iExists _; iFrame).
    - wp_pures. iApply "HΦ". by repeat (iExists _; iFrame).
  }
  replace (bool_decide (b = v)) with false; last first.
  { rewrite bool_decide_eq_false_2; done. }
  wp_pures. wp_load.

  iApply ("IH" $! hd' vs with "[SBphys']"); auto.
  iNext. iIntros "SBphys".
  replace (bool_decide (v ∈ vs)) with (bool_decide (v ∈ b::vs)).
  - iApply "HΦ". iExists l, hd'; by iFrame.
  - destruct (decide (v ∈ vs)).
    + rewrite bool_decide_eq_true_2. 2: apply elem_of_cons; by right.
      rewrite bool_decide_eq_true_2; auto.
    + rewrite bool_decide_eq_false_2. 2: apply not_elem_of_cons; auto.
      rewrite bool_decide_eq_false_2; auto.
Qed.

Lemma seq_bag_contains_spec :
  seq_bag_contains_spec' SeqBag.
Proof.
  iIntros (seqBag vs v E Φ) "SB HΦ";
    iDestruct "SB" as (hd) "(SBhd & SBphys)".
  wp_rec. wp_pures. wp_load. wp_let.
  iApply (seq_bag_contains_loop_spec hd vs v with "SBphys"); auto.
  iNext. iIntros "SBphys". iApply "HΦ". iExists hd; by iFrame.
Qed. *)

End slot_bag.

Definition slot_bag_impl Σ `{!noprolG Σ, !atomicG Σ, !ro_ptstoG Σ, !slot_bagG Σ}
    : spec_slot_bag.slot_bag_spec Σ := {|
  spec_slot_bag.Slot := Slot;
  spec_slot_bag.SeenSlot := SeenSlot;
  spec_slot_bag.IsSlotBag := IsSlotBag;
  spec_slot_bag.SlotBag := SlotBag;
  spec_slot_bag.SeenSlotList := SeenSlotList;

  spec_slot_bag.Slot_Timeless := Slot_Timeless;
  spec_slot_bag.SeenSlot_Timeless := SeenSlot_Timeless;
  spec_slot_bag.SeenSlot_Persistent := SeenSlot_Persistent;
  spec_slot_bag.IsSlotBag_Timeless := IsSlotBag_Timeless;
  spec_slot_bag.IsSlotBag_Persistent := IsSlotBag_Persistent;
  spec_slot_bag.SlotBag_Timeless := SlotBag_Timeless;
  spec_slot_bag.SlotBag_Objective := SlotBag_Objective;
  spec_slot_bag.SeenSlotList_Persistent := SeenSlotList_Persistent;

  spec_slot_bag.slot_bag_new_spec := slot_bag_new_spec;
  spec_slot_bag.slot_bag_acquire_slot_spec := slot_bag_acquire_slot_spec;
  spec_slot_bag.slot_bag_read_head_spec := slot_bag_read_head_spec;
  spec_slot_bag.slot_set_spec := slot_set_spec;
  spec_slot_bag.slot_unset_spec := slot_unset_spec;
  spec_slot_bag.slot_read_value_spec := slot_read_value_spec;
  spec_slot_bag.slot_read_next_spec := slot_read_next_spec;

  spec_slot_bag.Slot_SeenSlot := Slot_SeenSlot;
  spec_slot_bag.SeenSlotList_SeenSlot := SeenSlotList_SeenSlot;
  spec_slot_bag.SlotBag_lookup := SlotBag_lookup;
  spec_slot_bag.SlotBag_prefix := SlotBag_prefix;
  spec_slot_bag.SlotBag_NoDup := SlotBag_NoDup;
  spec_slot_bag.SlotBag_SeenSlot := SlotBag_SeenSlot;
  spec_slot_bag.SeenSlot_valid := SeenSlot_valid;
  spec_slot_bag.SlotBag_snap := SlotBag_snap;

  (* spec_slot_bag.seq_bag_new_spec := seq_bag_new_spec;
  spec_slot_bag.seq_bag_add_spec := seq_bag_add_spec;

  spec_slot_bag.seq_bag_contains_spec := seq_bag_contains_spec; *)
|}.
