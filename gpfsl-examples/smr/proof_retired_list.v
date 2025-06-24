From gpfsl.logic Require Import new_delete atomics.

From iris.proofmode Require Import tactics.
From gpfsl.logic Require Export lifting proofmode.

From gpfsl.examples Require Import list_helper loc_helper map_seq.
From gpfsl.examples.smr Require Import notation code_retired_list spec_retired_list.

Set Printing Projections.

Section retired_list.
Context `{!noprolG Σ, !atomicG Σ}.
Notation vProp := (vProp Σ).

(* toHeadHist from proof_treiber_at.v *)

Definition toHeadHist (start : time) (LVs : list (option loc * view)) : absHist :=
  map_seqP start ((λ olv, (#(oloc_to_lit olv.1), olv.2)) <$> LVs).

Lemma toHeadHist_lookup_Some t0 LVs t v V :
  toHeadHist t0 LVs !! t = Some (v, V) ↔
  (t0 ≤ t)%positive
  ∧ ∃ on, v = #(oloc_to_lit on)
  ∧ LVs !! (Pos.to_nat t - Pos.to_nat t0)%nat = Some (on, V).
Proof.
  rewrite lookup_map_seqP_Some. f_equiv.
  rewrite list_lookup_fmap fmap_Some. split.
  - intros ([] & ? & ?). simplify_eq. eauto. 
  - intros (on & -> & ?). eauto.
Qed.

Lemma toHeadHist_lookup_None t0 LVs t :
  (toHeadHist t0 LVs) !! t = None ↔
  (t < t0)%positive ∨ (t0 +p (length LVs) ≤ t)%positive.
Proof. by rewrite lookup_map_seqP_None fmap_length. Qed.

Lemma toHeadHist_lookup_Some_is_comparable_nullable_loc LVs t0 t v V (on : option loc) :
  toHeadHist t0 LVs !! t = Some (v, V) →
  ∃ vl : lit, v = #vl ∧ lit_comparable (oloc_to_lit on) vl.
Proof.
  rewrite toHeadHist_lookup_Some. intros (? & on' & -> & _).
  exists (oloc_to_lit on'). split; [done|].
  destruct on, on'; constructor.
Qed.

Lemma toHeadHist_insert t0 LVs t on V  :
  (Pos.to_nat t - Pos.to_nat t0)%nat = length LVs →
  (1 ≤ length LVs)%nat →
  <[t := (#(oloc_to_lit on), V)]>(toHeadHist t0 LVs) =
  toHeadHist t0 (LVs ++ [(on, V)]).
Proof.
  intros EQ ?. apply map_eq.
  intros i. case (decide (i = t)) => [->|?].
  - rewrite lookup_insert. symmetry.
    apply toHeadHist_lookup_Some. split; [lia|].
    rewrite EQ !lookup_app_r // Nat.sub_diag /=. eauto.
  - rewrite lookup_insert_ne; [|done].
    destruct (toHeadHist t0 LVs !! i) as [[vi Vi]|] eqn:Eqi; rewrite Eqi; symmetry.
    + apply toHeadHist_lookup_Some in Eqi as (Letn & on' & -> & Eq1).
      apply toHeadHist_lookup_Some. split; [done|].
      exists on'. split; [done|]. by apply (lookup_app_l_Some _ _ _ _ Eq1).
    + apply toHeadHist_lookup_None.
      apply toHeadHist_lookup_None in Eqi as [?|Eqi]; [by left|right].
      rewrite app_length /=. move : Eqi.
      rewrite Nat.add_1_r pos_add_succ_r_2.
      rewrite (_: t0 +p length LVs = t); [lia|]. rewrite -EQ /pos_add_nat; lia.
Qed.

(* hd is the head of a linked list representing xs *)
Fixpoint phys_list (hd : lit) (xs : list (loc * nat * nat)) : vProp :=
  match xs with
  | [] => ⌜hd = LitInt NULL⌝
  | (x, size, epoch) :: xs =>
    ∃ (p : loc) (nxt : option loc), ⌜hd = LitLoc p⌝ ∗
    (p >> rNodeNext) ↦ #(oloc_to_lit nxt) ∗
    (p >> rNodePtr) ↦ #x ∗
    (p >> rNodePtrSize) ↦ #size ∗
    (p >> rNodeEpoch) ↦ #epoch ∗
    ⎡ † p … rNodeSize ⎤ ∗
    phys_list (oloc_to_lit nxt) xs
  end.

Definition RetiredNode (rNode ptr : loc) (next : option loc) (size : nat) (epoch : nat) : vProp :=
  (rNode >> rNodeNext) ↦ #(oloc_to_lit next) ∗
  (rNode >> rNodePtr) ↦ #ptr ∗
  (rNode >> rNodePtrSize) ↦ #size ∗
  (rNode >> rNodeEpoch) ↦ #epoch ∗
  ⎡ † rNode … rNodeSize ⎤.

Definition IsRetiredList γ (rList : loc) : vProp :=
  ∃ ζ0, (rList >> rSetHead) sn⊒{γ} ζ0.

Definition RetiredList γ (rList : loc) (rs : list (loc * nat * nat)) : vProp :=
  ∃ t0 Vb Vh hd LVs,
    let ζ := (toHeadHist t0 (LVs ++ [(hd, Vh)])) in
    @{Vb} (rList >> rSetHead) at↦{γ} ζ ∗
    @{Vh} phys_list (oloc_to_lit hd) rs.

Definition RetiredNodes (rNode : option loc) (rs : list (loc * nat * nat)) : vProp :=
  phys_list (oloc_to_lit rNode) rs.

Global Instance phys_list_timeless hd xs: Timeless (phys_list hd xs).
Proof.
  revert hd. induction xs; simpl; [apply _|].
  intros. repeat case_match. subst. apply _.
Qed.
Global Instance RetiredNode_Timeless rNode ptr next size epoch:
  Timeless (RetiredNode rNode ptr next size epoch).
Proof. apply _. Qed.
Global Instance IsRetiredList_Timeless γ rList: Timeless (IsRetiredList γ rList).
Proof. apply _. Qed.
Global Instance RetiredList_Timeless γ rList rs: Timeless (RetiredList γ rList rs).
Proof. apply _. Qed.
Global Instance RetiredNodes_Timeless rNode rs: Timeless (RetiredNodes rNode rs).
Proof. apply _. Qed.

Global Instance RetiredList_Objective γ rList rs: Objective (RetiredList γ rList rs).
Proof. apply _. Qed.

Lemma retired_node_new_spec :
  retired_node_new_spec' RetiredNode.
Proof.
  iIntros (?????) "_ HΦ".
  wp_lam.
  wp_apply wp_new; [done..|].
  iIntros (rNode) "([†r | %c] & r & _)"; [|clear -c; lia].
  rewrite !own_loc_na_vec_cons own_loc_na_vec_nil !shift_nat_assoc. simpl.
  iDestruct "r" as "(r.next↦ & r.ptr↦ & r.size↦ & r.epoch↦ & _)".
  wp_let.
  repeat (wp_op; try rewrite shift_0; wp_write).
  iApply "HΦ". iFrame. rewrite shift_0. iFrame.
Qed.

Lemma retired_node_next_spec :
  retired_node_next_spec' RetiredNode.
Proof.
  iIntros (???????) "[r.next↦ ?] HΦ".
  wp_rec. wp_pures. wp_read.
  iApply "HΦ". iFrame.
Qed.

Lemma retired_node_ptr_spec :
  retired_node_ptr_spec' RetiredNode.
Proof.
  iIntros (???????) "(? & r.ptr↦ & ?) HΦ".
  wp_rec. wp_pures. wp_read.
  iApply "HΦ". iFrame.
Qed.

Lemma retired_node_size_spec :
  retired_node_size_spec' RetiredNode.
Proof.
  iIntros (???????) "(? & ? & r.size↦ & ?) HΦ".
  wp_rec. wp_pures. wp_read.
  iApply "HΦ". iFrame.
Qed.

Lemma retired_node_epoch_spec :
  retired_node_epoch_spec' RetiredNode.
Proof.
  iIntros (???????) "(? & ? & ? & r.epoch↦ & ?) HΦ".
  wp_rec. wp_pures. wp_read.
  iApply "HΦ". iFrame.
Qed.

Lemma retired_node_drop_spec :
  retired_node_drop_spec' RetiredNode.
Proof.
  iIntros (???????) "(r.next↦ & r.ptr↦ & r.size↦ & r.epoch↦ & †r) HΦ".
  iAssert (rNode ↦∗ [ #(oloc_to_lit next); #r; #size; #epoch ])%I with "[-†r HΦ]" as "r".
  { rewrite !own_loc_na_vec_cons own_loc_na_vec_nil !shift_nat_assoc shift_0. iFrame. }
  wp_lam.
  wp_apply (wp_delete with "[-HΦ]"); [done| |iFrame|]; [done|].
  iApply "HΦ".
Qed.

Lemma retired_list_new_spec :
  retired_list_new_spec' IsRetiredList RetiredList.
Proof.
  iIntros (??) "_ HΦ".
  wp_lam.
  wp_apply wp_new; [done..|]. 
  iIntros (rSet) "(_ & rs↦ & _)".
  rewrite own_loc_na_vec_singleton.
  wp_pures. rewrite shift_0. wp_apply wp_fupd. wp_write.
  iApply "HΦ".

  iMod (AtomicPtsTo_from_na with "rs↦") as (γ t0 V0) "(⊒V0 & rs⊒ & rs↦)".
  iDestruct (AtomicPtsTo_SW_to_CON_1 with "rs↦ rs⊒") as "[rs↦ rs⊒]".
  iDestruct (view_at_intro_incl with "rs↦ ⊒V0") as (Vb) "(_ & _ & rs↦)".
  iDestruct (AtomicSync_AtomicSeen with "rs⊒") as "rs⊒".
  iModIntro. iExists γ. iSplitL "rs⊒".
  - iExists _. rewrite shift_0. by iFrame.
  - iExists _, _, _, None, []. rewrite shift_0. by iFrame.
Qed.

Lemma retired_list_push_spec :
  retired_list_push_spec' RetiredNode IsRetiredList RetiredList.
Proof.
  iIntros (?????????) "r↦ IsRs % AU".
  iDestruct "r↦" as "(r.next↦ & r.ptr↦ & r.size↦ & r.epoch↦ & †r)".
  iDestruct "IsRs" as (ζ0) "rs⊒".
  iLöb as "IH" forall (next ζ0).
  wp_rec. wp_op.

  wp_bind (!ʳˡˣ _)%E.
  iMod "AU" as (xs1) "[>F [Abort _]]".
  iDestruct "F" as (t0 Vb Vh1 hd1 LVs1) "(rs↦ & Hphys)".
  iDestruct (monPred_in_bot) as "#⊒∅".
  wp_apply (AtomicSeen_relaxed_read with "[$rs⊒ $rs↦ $⊒∅]"); [done|].
  iIntros (t1 v V1 V1' ζ1) "(([_ %Subζ1] & %Eqζ1t1 & _) & ⊒V1' & _ & rs⊒ & rs↦)".
  iDestruct (view_at_elim with "⊒V1' rs⊒") as "rs⊒".
  iDestruct "rs⊒" as "#rs⊒".
  iMod ("Abort" with "[rs⊒ rs↦ Hphys]") as "AU".
  { iNext. repeat iExists _. iFrame. }

  assert (EQ := lookup_weaken _ _ _ _ Eqζ1t1 Subζ1).
  apply toHeadHist_lookup_Some in EQ as (_ & hd & -> & _).

  iModIntro. clear.
  wp_pures. rewrite shift_0. wp_write. clear next. wp_op. rewrite shift_0.

  wp_bind (casʳᵉˡ(_, _, _))%E.
  iMod "AU" as (xs2) "[>F AU]".
  iDestruct "F" as (t0 Vb Vh2 hd2 LVs2) "(rs↦ & Hphys)". rewrite shift_0.
  iCombine "r.next↦ r.ptr↦ r.size↦ r.epoch↦ †r" as "r".
  iDestruct (view_at_intro with "r") as (V0) "[#⊒V0 r]".
  wp_apply (AtomicSeen_CON_CAS _ _ _ _ _ _ _ (oloc_to_lit hd) #rNode _ V0
    with "[$rs⊒ $rs↦ $⊒V0]"); [done..| |done|].
  { intros t v NE. rewrite lookup_fmap_Some'.
    intros ([] & <- & ?).
    by eapply toHeadHist_lookup_Some_is_comparable_nullable_loc. }
  iClear "rs⊒".
  iIntros (b t2 v Vr V2 ζ2 ζn) "(F & #⊒V2 & rs⊒ & rs↦ & Case)".
  iDestruct "F" as %([_ Subζ2] & Eqζ2t2 & _ & LeV0V2).

  iDestruct "Case" as "[[F _]|[F1 F2]]".
  { (* fail *)
    iDestruct "F" as %(-> & NEQ & ->).
    iDestruct "AU" as "[Abort _]".
    iDestruct (view_at_elim with "⊒V2 rs⊒") as "rs⊒".
    iDestruct (view_at_elim with "⊒V0 r") as "r".
    iDestruct "rs⊒" as "#rs⊒".
    iMod ("Abort" with "[rs⊒ rs↦ Hphys]") as "AU".
    { iNext. repeat iExists _. rewrite !shift_0. iFrame. }
    
    iModIntro. wp_if.
    iDestruct "r" as "(r.next↦ & r.ptr↦ & r.size↦ & r.epoch↦ & †r)".
    iApply ("IH" with "r.next↦ r.ptr↦ r.size↦ r.epoch↦ †r rs⊒ AU").
  }

  (* success *)
  iClear "IH".
  iDestruct "F1" as %[-> ->].
  iDestruct "F2" as (Vw) "((%EqNone & %Eqζn &_& %LeVrVw &_&_&_& %LeV2Vw) & _ & _)".

  (* iDestruct (view_at_mono_2 V0 V2 with "r") as "r"; [done|].
  iClear "⊒V0". clear LeV0V2 V0. *)

  assert (EqSome := lookup_weaken _ _ _ _ Eqζ2t2 Subζ2).
  rewrite Eqζn lookup_insert_ne in EqSome; [|clear; lia].
  apply toHeadHist_lookup_Some in EqSome as (Le_t0_t2 & hd' & Eqhd & EqLVs2).
  assert (hd' = hd) as ->.
  { clear -Eqhd. destruct hd, hd'; by inversion Eqhd. }
  clear Subζ2 Eqζ2t2 Eqhd.

  assert (EqLength: (Pos.to_nat t2 - Pos.to_nat t0)%nat = length LVs2).
  { clear -EqNone Le_t0_t2 EqLVs2.
    assert (LtLength := lookup_lt_Some _ _ _ EqLVs2).
    apply toHeadHist_lookup_None in EqNone as [?|LE]; [exfalso; lia|].
    apply : (anti_symm (le)).
    - clear -LtLength. rewrite app_length /= in LtLength. lia.
    - clear -LE. rewrite app_length /= /pos_add_nat in LE. lia. }
  rewrite EqLength in EqLVs2.
  assert (Vh2 = Vr ∧ hd = hd2) as [-> ->].
  { clear -EqLVs2. apply lookup_last_Some_2 in EqLVs2. by inversion EqLVs2. }
  clear EqNone EqLVs2.

  iDestruct "AU" as "[_ Commit]".
  iDestruct (view_at_elim with "⊒V2 rs⊒") as "rs⊒".
  rewrite Eqζn.
  assert (#rNode = #(oloc_to_lit (Some rNode)))%I as ->; auto.
  rewrite toHeadHist_insert; first last.
  { rewrite app_length. simpl. clear. lia. }
  { rewrite app_length. simpl. clear -Le_t0_t2 EqLength. lia. }
  iMod ("Commit" with "[-]") as "HΦ".
  { repeat iExists _. rewrite shift_0. iFrame.
    iExists _. rewrite shift_0. by iFrame. }
  
  iModIntro. clear. wp_if. by iApply "HΦ".
Qed.

Lemma retired_list_pop_all_spec :
  retired_list_pop_all_spec' IsRetiredList RetiredList RetiredNodes.
Proof.
  iIntros (????) "IsRs % AU".
  iDestruct "IsRs" as (ζ0) "rs⊒".
  wp_lam. wp_op.
  iLöb as "IH" forall (ζ0).
  wp_rec.

  wp_bind (!ʳˡˣ _)%E.
  iMod "AU" as (xs1) "[>F [Abort _]]".
  iDestruct "F" as (t0 Vb Vh1 hd1 LVs1) "(rs↦ & Hphys)".
  iDestruct (monPred_in_bot) as "#⊒∅".
  wp_apply (AtomicSeen_relaxed_read with "[$rs⊒ $rs↦ $⊒∅]"); [done|].
  iIntros (t1 v V1 V1' ζ1) "(([_ %Subζ1] & %Eqζ1t1 & _) & ⊒V1' & _ & rs⊒ & rs↦)".
  iDestruct (view_at_elim with "⊒V1' rs⊒") as "rs⊒".
  iDestruct "rs⊒" as "#rs⊒".
  iMod ("Abort" with "[rs⊒ rs↦ Hphys]") as "AU".
  { iNext. repeat iExists _. iFrame. }

  assert (EQ := lookup_weaken _ _ _ _ Eqζ1t1 Subζ1).
  apply toHeadHist_lookup_Some in EQ as (_ & hd & -> & _).

  iModIntro. clear.
  wp_pures.

  wp_bind (casᵃᶜ(_, _, _))%E.
  iMod "AU" as (xs2) "[>F AU]".
  iDestruct "F" as (t0 Vb Vh2 hd2 LVs2) "(rs↦ & Hphys)". rewrite !shift_0.
  iMod (rel_objectively_intro (⊒∅) _ with "[]") as "#△⊒∅".
  { iApply (objective_objectively with "⊒∅"). }
  wp_apply (AtomicSeen_CON_CAS _ _ _ _ _ _ _ (oloc_to_lit hd) #0 _ ∅
    with "[$rs⊒ $rs↦ $⊒∅]"); try done.
  { intros t v NE. rewrite lookup_fmap_Some'.
    intros ([] & <- & ?).
    by eapply toHeadHist_lookup_Some_is_comparable_nullable_loc. }
  iClear "rs⊒".
  iIntros (b t2 v Vr V2 ζ2 ζn) "(F & #⊒V2 & rs⊒ & rs↦ & Case)".
  iDestruct "F" as %([_ Subζ2] & Eqζ2t2 & _ & _).

  iDestruct "Case" as "[[F _]|[F1 F2]]".
  { (* fail *)
    iDestruct "F" as %(-> & NEQ & ->).
    iDestruct "AU" as "[Abort _]".
    iDestruct (view_at_elim with "⊒V2 rs⊒") as "rs⊒".
    iDestruct "rs⊒" as "#rs⊒".
    iMod ("Abort" with "[rs⊒ rs↦ Hphys]") as "AU".
    { iNext. repeat iExists _. rewrite !shift_0. iFrame. }
    
    iModIntro. wp_if.
    iApply ("IH" with "rs⊒ AU").
  }

  (* success *)
  iClear "IH".
  iDestruct "F1" as %[-> ->].
  iDestruct "F2" as (Vw) "((%EqNone & %Eqζn &_& %LeVrVw & _) & _ & %LeVwV2)".

  assert (EqSome := lookup_weaken _ _ _ _ Eqζ2t2 Subζ2).
  rewrite Eqζn lookup_insert_ne in EqSome; [|clear; lia].
  apply toHeadHist_lookup_Some in EqSome as (Le_t0_t2 & hd' & Eqhd & EqLVs2).
  assert (hd' = hd) as ->.
  { clear -Eqhd. destruct hd, hd'; by inversion Eqhd. }
  clear Subζ2 Eqζ2t2 Eqhd.

  assert (EqLength: (Pos.to_nat t2 - Pos.to_nat t0)%nat = length LVs2).
  { clear -EqNone Le_t0_t2 EqLVs2.
    assert (LtLength := lookup_lt_Some _ _ _ EqLVs2).
    apply toHeadHist_lookup_None in EqNone as [?|LE]; [exfalso; lia|].
    apply : (anti_symm (le)).
    - clear -LtLength. rewrite app_length /= in LtLength. lia.
    - clear -LE. rewrite app_length /= /pos_add_nat in LE. lia. }
  rewrite EqLength in EqLVs2.
  assert (Vh2 = Vr ∧ hd = hd2) as [-> ->].
  { clear -EqLVs2. apply lookup_last_Some_2 in EqLVs2. by inversion EqLVs2. }
  clear EqNone EqLVs2.

  iDestruct "AU" as "[_ Commit]".
  iDestruct (view_at_elim with "⊒V2 rs⊒") as "rs⊒".
  iDestruct (view_at_mono_2 Vr V2 with "Hphys") as "Hphys"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V2 Hphys") as "Hphys".
  rewrite Eqζn. 
  assert (#0 = #(oloc_to_lit None))%I as ->; auto.
  rewrite toHeadHist_insert; first last.
  { rewrite app_length. simpl. clear. lia. }
  { rewrite app_length. simpl. clear -Le_t0_t2 EqLength. lia. }
  iMod ("Commit" with "[-]") as "HΦ".
  { iSplitR "Hphys".
    - repeat iExists _. rewrite !shift_0. by iFrame.
    - unfold RetiredNodes. by iFrame. }
  
  iModIntro. clear. wp_if. by iApply "HΦ".
Qed.

Lemma retired_nodes_cons :
  retired_nodes_cons' RetiredNode RetiredNodes.
Proof.
  iIntros (rNode rs). iSplit.
  - iIntros "RNodes". rewrite /RetiredNodes /=.
    destruct rs as [|[[r s] e] rs]; simpl.
    + iDestruct "RNodes" as %[=].
    + iDestruct "RNodes" as (? nxt [= <-]) "(?&?&?&?&?&?)".
      repeat iExists _. by iFrame.
  - iDestruct 1 as (r rs' next size epoch ->) "(RNode & RNodes)".
    rewrite /RetiredNodes /RetiredNode /=. repeat iExists _. by iFrame.
Qed.
End retired_list.

Definition retired_list_impl Σ `{!noprolG Σ, !atomicG Σ} : spec_retired_list.retired_list_spec Σ := {|
  spec_retired_list.RetiredNode := RetiredNode;
  spec_retired_list.RetiredList := RetiredList;
  spec_retired_list.RetiredNodes := RetiredNodes;

  spec_retired_list.RetiredNode_Timeless := RetiredNode_Timeless;
  spec_retired_list.IsRetiredList_Timeless := IsRetiredList_Timeless;
  spec_retired_list.RetiredList_Timeless := RetiredList_Timeless;
  spec_retired_list.RetiredNodes_Timeless := RetiredNodes_Timeless;

  spec_retired_list.RetiredList_Objective := RetiredList_Objective;

  spec_retired_list.retired_node_new_spec := retired_node_new_spec;
  spec_retired_list.retired_node_next_spec := retired_node_next_spec;
  spec_retired_list.retired_node_ptr_spec := retired_node_ptr_spec;
  spec_retired_list.retired_node_size_spec := retired_node_size_spec;
  spec_retired_list.retired_node_epoch_spec := retired_node_epoch_spec;
  spec_retired_list.retired_node_drop_spec := retired_node_drop_spec;
  spec_retired_list.retired_list_new_spec := retired_list_new_spec;
  spec_retired_list.retired_list_push_spec := retired_list_push_spec;
  spec_retired_list.retired_list_pop_all_spec := retired_list_pop_all_spec;

  spec_retired_list.retired_nodes_cons := retired_nodes_cons;
|}.
