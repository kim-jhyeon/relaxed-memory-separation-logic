From iris.algebra Require Import auth gset.
From iris.base_logic.lib Require Import invariants ghost_map ghost_var.
From iris.proofmode Require Import tactics.
From gpfsl Require Import proofmode notation.
From gpfsl.examples.smr Require Import spec_slot_bag_onat spec_retired_list.
From gpfsl.examples.smr.helpers Require Import map set.
From gpfsl.examples.smr.logic Require Import token2 coP_ghost_map epoch_history mono_nats ghost_vars reclamation dvcinv.
From gpfsl.examples.smr.rcu Require Import code base_spec base_proof_def_lemma.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc.
From iris.prelude Require Import prelude.
From gpfsl.logic Require Import logatom atomics invariants.

Set Printing Projections.

Section rcu_do_reclamation.
Context `{!noprolG Σ, !atomicG Σ, !rcuG Σ}.
Notation vProp := (vProp Σ).
Notation iProp := (iProp Σ).
Local Open Scope nat_scope.

Context (N : namespace) (DISJN : N ## histN).

Context (sbs : slot_bag_spec Σ) (rls : retired_list_spec Σ).

Implicit Types
  (γd γsb γrl γtok γinfo γptrs γrs γU γR γV γe_nums γc_a : gname)
  (γsg γfen γuniq γge γges γeh γgeh γav : gname)
  (* (ptr, size, cinv name, initial view) *)
  (info : gmap aid (loc * nat * gname * view))
  (ptrs : gmap loc aid)
  (size_a : nat)
  (sbvmap : gmap loc (list (option nat * view)))
  (slist : list loc)
  (rL : list (loc * nat * nat))
  (ehist ehistF gehist gehistF : list (gset positive))
  (retired unlinked : gset aid)
  (ty : smr.common.type Σ)
  (SG : list gname)
  (hfen : HistFence_type) (Hfen : list HistFence_type)
  (Vi_a : view)
  (MaV : gmap aid view)
  .

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

(* FIXME: We cannot assert `γd = encode (...)` directly in `may_advance_spec` and `try_advance_spec`. So temporarily defined wrapper of it *)
Definition encode_wrapper γd (γsb γrl γtok γinfo γptrs γeh γgeh γrs γU γV γR γe_nums γfen γge γges γav : gname) (d lBag rList : loc) : Prop :=
  γd = encode (γsb, γrl, γtok, γinfo, γptrs, γeh, γgeh, γrs,
                γU, γV, γR, γe_nums, γfen, γge, γges, γav, d, lBag, rList).

(* Loop invariant of `may_advance` *)
Definition may_advance_loop_inv (idx : nat) γsb γe_nums lBag (sslist : list loc) hfen e : vProp :=
  ⎡ mono_nats_lb γe_nums (sids_from idx) e ⎤ ∗
  [∗ list] si↦slot ∈ (drop idx sslist),
    ∃ vs i V,
      (∃ Vb, @{Vb} sbs.(SeenSlot) γsb lBag slot (idx + si) vs) ∗
      (* Read `i`th message with acquire ordering *)
      ⊒V ∗ ⌜ vs.*2 !! i = Some V ⌝ ∗
      (* Success condition of `may_advance` operation *)
      ⌜ vs.*1 !! i = Some None ∨ vs.*1 !! i = Some (Some e) ⌝ ∗
      (* If we already observed this slot from SC fence,
         then slot message `i` should be not earlier than what we observed from SC fence *)
      ⌜ ∀ vs', hfen.(slot_obs) !! (idx + si)%nat = Some vs' → length vs' - 1 ≤ i ⌝
.

(* Specification of `may_advance`, which checks whether we can update the global epoch from `e` to `e+1` *)
Lemma may_advance_spec :
  ∀ γd d (e : nat) hfen fidx γsb γrl γtok γinfo γptrs γeh γgeh γrs γU γV γR γe_nums γfen γge γges γav (lBag rList : loc) tid,
  encode_wrapper γd γsb γrl γtok γinfo γptrs γeh γgeh γrs γU γV γR γe_nums γfen γge γges γav d lBag rList →
  e ≤ hfen.(ge_no) →
  RcuDomain N sbs rls γd d -∗
  ⎡ mono_list_idx_own γfen fidx hfen ⎤ -∗
  Seen sbs γsb γge γges lBag hfen -∗
  {{{ True }}}
    may_advance [ #lBag; #e] @ tid; ⊤
  {{{ (b : bool) V, RET #b; ⊒V ∗
      (* If it returned `true`, then it is guaranteed that no other guards will be activated at an epoch earlier than `e` *)
      ⎡ mono_nats_lb γe_nums ⊤ (match b with | true => e | false => e-1 end) ⎤ ∗

      (* Conditions on the messages written in the slot for each guard *)
      match b with
      | true =>
          [∗ map] si↦vs ∈ hfen.(slot_obs),
            ∃ vs' (i : nat) V',
              (∃ slot Vb, @{Vb} sbs.(SeenSlot) γsb lBag slot si vs') ∗
              ⌜ length vs - 1 ≤ i
                (* Read `i`th message with acquire ordering *)
              ∧ vs'.*2 !! i = Some V' ∧ V' ⊑ V
                (* Success condition of `may_advance` operation
                   : `si`th guard is either (1) inactive, or (2) activated at the epoch `e` *)
              ∧ (vs'.*1 !! i = Some None ∨ vs'.*1 !! i = Some (Some e)) ⌝
      | false => emp
      end }}}.
Proof.
  intros. rename H into Hγd. rename H0 into LEehfen. unfold encode_wrapper in Hγd.
  iIntros "#D #IDXfidx #HFOhfen". iIntros (Φ) "!> _ HΦ".
  iDestruct "D" as (?) "[⊒Vbrcu Inv]".
  wp_pure _ credit:"£". wp_pures. rewrite -[Z.to_nat 0]/(0%nat). wp_bind (!ᵃᶜ _)%E.

  (* Inv access 1: read slot bag head *)
  Local Opaque RcuDomainInternal.
  iInv "Inv" as "H" "Inv_close".
  Local Transparent RcuDomainInternal.
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?????????????????? info1 ptrs1 sbvmap1 slist1 rL1 ehist1
    gehist1 MaV1 Hfen1 Eg1 omog1 mog1 Vbg1) "H".
  iDestruct "H" as "(%Hγd' & Hγinfo●1 & Hγptrs●1 & Hγeh●1 & H)".
  iDestruct "H" as "(Hγgeh●1 & %EQlengehist1 & Hγrs●1 & Hγav●1 & %EQdomMaV1 & #ARE1 & Hγsb●1 & H)".
  iDestruct "H" as "(Hγrl●1 & (Hγfen●1 & #HFMono1 & #HFR1) & GEI1 & SI1 & UF1 & %Subehist1info1 & H)".
  iDestruct "H" as "([%VALlenehist1 %EQlenomog1] & Hγge●1 & d₂↦ & #GEMI1 & d↦ & d₁↦ & #SRI@Vbrcu & H)".
  iDestruct "H" as "(API1 & RecInfo1 & BIG_rL1 & %COND_info1_ptrs1)".
  smr.helpers.encode.encode_agree Hγd.
  set R1 := fold_hist ehist1.
  set ge1 := length ehist1 - 1.

  iDestruct (view_at_elim with "⊒Vbrcu SRI@Vbrcu") as "SRI".
  iDestruct "SRI" as "[ISB _]".

  have [obs1 CONDobs1] : ∃ (obs1 : option nat),
    match obs1 with
    | Some idx =>
        idx ∈ dom hfen.(slot_obs) ∧
        ∀ si, si ∈ dom hfen.(slot_obs) → si ≤ idx
    | None => hfen.(slot_obs) = ∅
    end.
  { clear. destruct hfen as [e so]. simpl. clear e.
    induction so as [|si vs so] using map_ind; [by exists None|].
    destruct IHso as [obs1 CONDobs1].
    destruct obs1 as [idx|].
    - destruct (le_lt_dec idx si) as [LEidxsi|LTsiidx].
      + exists (Some si). rewrite dom_insert_L. split; [set_solver-|].
        intros si' IN. rewrite elem_of_union elem_of_singleton in IN.
        destruct IN as [-> | IN]; [done|].
        destruct CONDobs1 as [_ COND].
        apply COND in IN. lia.
      + exists (Some idx). destruct CONDobs1 as [idxIN COND].
        rewrite dom_insert_L. split; [set_solver +idxIN|].
        intros si' IN. rewrite elem_of_union elem_of_singleton in IN.
        destruct IN as [-> | IN]; [lia|]. apply COND. done.
    - subst so. exists (Some si). rewrite dom_insert_L. split; [set_solver-|].
      intros si' IN. rewrite dom_empty_L (_: {[si]} ∪ ∅ = {[si]}) in IN; [|set_solver-].
      rewrite elem_of_singleton in IN. lia. }

  wp_apply (sbs.(slot_bag_read_head_spec) obs1 with "[$Hγsb●1 $ISB]"); [solve_ndisj|..].
  { destruct obs1 as [idx|]; [|done].
    destruct CONDobs1 as [idxIN _].
    rewrite elem_of_dom in idxIN. destruct idxIN as [vs hfenidx].
    iDestruct "HFOhfen" as "[_ BIG]".
    iDestruct (big_sepM_lookup with "BIG") as "H"; [exact hfenidx|].
    iDestruct "H" as (?) "SeenSlot". repeat iExists _. iFrame "SeenSlot". }
  iIntros (sslist1) "([%PREsslist1slist1 %CONDlensslist1] & Hγsb●1 & #SeenSlotList)".

  (* Get ⎡ mono_nats_lb ... ⎤ from `SlotInfos`, which is necessary to initialize the loop invariant *)
  iAssert (|==> ⎡ mono_nats_lb γe_nums (sids_from (length sslist1)) e ⎤ ∗
      SlotInfos γV γtok γeh γe_nums γfen slist1 sbvmap1 ge1 ∗
      OmoAuth γge γges (1 / 2) Eg1 omog1 mog1 loc_interpretable ∗
      ⎡ mono_list_auth_own γfen 1 Hfen1 ⎤)%I
      with "[SI1 Hγge●1 Hγfen●1]" as ">(#Hγe_nums◯_sslist1 & SI1 & Hγge●1 & Hγfen●1)".
  { iAssert (⌜ e ≤ ge1 ⌝)%I with "[-]" as %LEege1.
    { iDestruct "HFOhfen" as "[H _]".
      iDestruct "H" as (omog geidx gev) "(Hγge◯ & _ & [%Hgeidx %EQgengeidx])".
      iDestruct (OmoAuth_OmoSnapOmo with "Hγge●1 Hγge◯") as %PRE.
      eapply lookup_omo_mono in Hgeidx as Hgeidx'; [|done].
      apply lookup_omo_lt_Some in Hgeidx' as LT.
      iPureIntro. lia. }

    destruct (decide (e = ge1)) as [->|NEQe]; last first.
    { (* If e < ge1, then we can get ⎡ mono_nats_lb γe_nums ... ⎤ easily
         since we already have ⎡ mono_nats_lb γe_nums ⊤ (ge1 - 1) ⎤ in `SlotInfos` *)
      iAssert (⎡ mono_nats_lb γe_nums ⊤ e ⎤)%I with "[-]" as "#Hγe_nums◯".
      { iDestruct "SI1" as (?) "(_ & H & _)".
        iDestruct (mono_nats_lb_le e with "H") as "H'"; [lia|].
        iFrame "H'". }

      iDestruct (mono_nats_lb_subseteq _ _ (sids_from (length sslist1)) with "Hγe_nums◯")
        as "Hγe_nums◯'"; [set_solver-|].
      iModIntro. iFrame. iFrame "Hγe_nums◯'". }

    iAssert (⌜ hfen.(ge_no) = ge1 ⌝)%I with "[-]" as %EQgenhfen.
    { iDestruct (fence_epoch_bound with "IDXfidx Hγfen●1 Hγge●1 HFR1") as %COND.
      iPureIntro. lia. }

    iAssert (|==> ⎡ mono_nats_lb γe_nums (sids_from (length slist1)) ge1 ⎤ ∗
        SlotInfos γV γtok γeh γe_nums γfen slist1 sbvmap1 ge1)%I with "[SI1]" as ">[#Hγe_nums◯_slist1 SI1]".
    { iDestruct "SI1" as (reclaimable1) "(SI1a & SI1b & SI1c & SI1d & SI1e)".
      iDestruct "SI1c" as (ge') "(%CONDge' & Hγe_nums● & CASE)".
      destruct (decide (ge' = ge1)) as [->|NEQge'ge1].
      { iModIntro. iDestruct (mono_nats_lb_get with "Hγe_nums●") as "#Hγe_nums◯".
        iFrame "Hγe_nums◯". iExists _. iFrame "SI1a SI1b SI1d SI1e".
        repeat iExists _. iFrame "Hγe_nums●".
        iDestruct "CASE" as "[CASE|%EQ]"; [|lia].
        iDestruct "CASE" as (fidx' hfen') "[IDX %EQ]". iSplitR; [iPureIntro; lia|].
        iLeft. iFrame. iPureIntro. done. }

      have EQge' : ge' = ge1 - 1 by lia. subst ge'.
      iMod (mono_nats_auth_update ge1 with "Hγe_nums●") as "[Hγe_nums● #Hγe_nums◯]"; [lia|].
      iModIntro. iFrame "Hγe_nums◯". iExists _. iFrame "SI1a SI1b SI1d SI1e".
      repeat iExists _. iFrame "Hγe_nums●". iSplitR; [iPureIntro; lia|]. iLeft.
      iFrame "IDXfidx". iPureIntro. done. }

    iAssert (|==> ⎡ mono_list_auth_own γfen 1 Hfen1 ⎤ ∗ SlotInfos γV γtok γeh γe_nums γfen slist1 sbvmap1 ge1 ∗
        [∗ list] si↦slot ∈ (drop (length sslist1) slist1), ⎡ mono_nats_lb γe_nums {[sid (length sslist1 + si)]} ge1 ⎤)%I
      with "[SI1 Hγfen●1]" as ">(Hγfen●1 & SI1 & #BIGγe_nums◯)".
    { iDestruct "SI1" as (reclaimable1) "(SI1a & #Hγe_nums◯ & SI1c & SI1d & SI1e)". iFrame "SI1a Hγe_nums◯ SI1c SI1d".
      rewrite -{3}(take_drop (length sslist1) slist1) big_sepL_app.
      rewrite -{2}(take_drop (length sslist1) slist1).
      iDestruct (big_sepL_app with "SI1e") as "[SI1e SI1e']". iFrame "SI1e".
      rewrite -big_sepL_sep.
      iApply (big_sepL_bupd_res with "Hγfen●1 SI1e' []").

      iModIntro. iIntros (si slot Hsi) "Hγfen●1 Inner".
      apply prefix_length in PREsslist1slist1 as LEpre.
      iMod (SlotInfosInner_mono_nats_lb_latest with "Inner IDXfidx Hγfen●1 HFMono1")
        as "(#Hγe_nums◯' & Inner & Hγfen●1)"; [done|..].
      { intros vs vs' Hvs Hvs'. exfalso.
        destruct obs1 as [idx|]; [|rewrite CONDobs1 in Hvs'; done].
        destruct CONDobs1 as [idxIN LEidx].
        rewrite take_length Nat.min_l in Hvs'; [|lia].
        have IN : length sslist1 + si ∈ dom hfen.(slot_obs) by rewrite elem_of_dom.
        apply LEidx in IN as H. lia. }

      iEval (rewrite take_length Nat.min_l; [|lia]) in "Hγe_nums◯'".
      iModIntro. iFrame. iFrame "Hγe_nums◯'". }

    iModIntro. iFrame.
    iDestruct "Hγe_nums◯_slist1" as "-#Hγe_nums◯".
    iDestruct "BIGγe_nums◯" as "-#BIGγe_nums◯". iClear "#".
    apply prefix_length in PREsslist1slist1 as LElen. clear -LElen.

    iInduction slist1 as [|slot slist1] "IH" using rev_ind.
    { destruct sslist1; [|simpl in LElen; lia]. simpl. iFrame "Hγe_nums◯". }

    rewrite app_length /=. rewrite app_length /= in LElen.
    destruct (decide (length sslist1 = length slist1 + 1)) as [EQlen|NEQlen].
    { rewrite EQlen. iFrame "Hγe_nums◯". }

    rewrite drop_app_le; [|lia].
    iDestruct (big_sepL_snoc with "BIGγe_nums◯") as "[BIG Hγe_nums◯']".
    rewrite drop_length (_: length sslist1 + (length slist1 - length sslist1) = length slist1); [|lia].
    iCombine "Hγe_nums◯ Hγe_nums◯'" as "Hγe_nums◯".
    rewrite -mono_nats_lb_union; last first.
    { rewrite /sids_from /sids_to disjoint_singleton_r. unfold not. intros H.
      rewrite elem_of_difference in H. destruct H as [_ H]. apply H.
      rewrite elem_of_list_to_set elem_of_list_fmap.
      eexists. split; [done|]. apply elem_of_seq. lia. }

    rewrite (_: length slist1 + 1 = S (length slist1)); [|lia].
    rewrite -sids_from_S.
    iApply ("IH" with "[] Hγe_nums◯ BIG"). iPureIntro. lia. }

  (* Prepare loop invariant before closing the invariant *)
  iAssert (may_advance_loop_inv (length sslist1) γsb γe_nums lBag sslist1 hfen e)%I with "[]" as "LInv".
  { iFrame "Hγe_nums◯_sslist1". rewrite drop_ge; [|lia]. iApply big_sepL_nil. done. }
  iDestruct (view_at_intro with "LInv") as (V1) "[#⊒V1 #LInv@V1]". iClear "LInv".

  (* Close the invariant *)
  iMod ("Inv_close" with "[Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
    Hγav●1 Hγfen●1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1]") as "_".
  { repeat iExists _. iFrame "Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
      Hγav●1 Hγfen●1 ARE1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1".
    iFrame "HFR1 HFMono1 SRI@Vbrcu GEMI1". iPureIntro. split_and!; try done. }

  iModIntro. wp_let. iClear "Hγe_nums◯_sslist1".
  rewrite (_: last sslist1 = last (take (length sslist1) sslist1)); [|by rewrite take_ge].
  have [idx [EQidx LEidx]] : ∃ idx, idx = length sslist1 ∧ idx ≤ length sslist1.
  { eexists. split; [done|]. done. }
  rewrite -EQidx. clear EQidx.
  iLöb as "IH" forall (idx V1 LEidx) "⊒V1 LInv@V1". (* Start Löb induction *)

  wp_pures. rewrite last_lookup' take_length Nat.min_l; [|lia].

  (* Termination condition of the loop: `idx = 0` *)
  destruct (decide (idx = 0)) as [->|NEQi]; last first.
  { (* If `idx ≠ 0`, then we are going to check `idx-1`th slot in this iteration *)
    have [slot Hslot] : is_Some (sslist1 !! (idx - 1)).
    { rewrite lookup_lt_is_Some. lia. }
    rewrite lookup_take; [|lia]. rewrite Hslot /=.
    wp_pure _ credit:"£". wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (!ᵃᶜ _)%E.

    (* Inv access 2: read value of the slot *)
    Local Opaque RcuDomainInternal.
    iInv "Inv" as "H" "Inv_close".
    Local Transparent RcuDomainInternal.
    iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
    iDestruct "H" as (?????????????????? info2 ptrs2 sbvmap2 slist2 rL2 ehist2
      gehist2 MaV2 Hfen2 Eg2 omog2 mog2 Vbg2) "H".
    iDestruct "H" as "(%Hγd' & Hγinfo●2 & Hγptrs●2 & Hγeh●2 & H)".
    iDestruct "H" as "(Hγgeh●2 & %EQlengehist2 & Hγrs●2 & Hγav●2 & %EQdomMaV2 & #ARE2 & Hγsb●2 & H)".
    iDestruct "H" as "(Hγrl●2 & (Hγfen●2 & #HFMono2 & #HFR2) & GEI2 & SI2 & UF2 & %Subehist2info2 & H)".
    iDestruct "H" as "([%VALlenehist2 %EQlenomog2] & Hγge●2 & d₂↦ & #GEMI2 & d↦ & d₁↦ & _ & H)".
    iDestruct "H" as "(API2 & RecInfo2 & BIG_rL2 & %COND_info2_ptrs2)".
    smr.helpers.encode.encode_agree Hγd.
    set R2 := fold_hist ehist2.
    set ge2 := length ehist2 - 1.
    iDestruct (fence_epoch_bound with "IDXfidx Hγfen●2 Hγge●2 HFR2") as %CONDgenhfen_2.

    iAssert (⌜ e ≤ ge2 ⌝)%I with "[-]" as %LEege2.
    { iDestruct "HFOhfen" as "[H _]".
      iDestruct "H" as (omog geidx gev) "(Hγge◯ & _ & [%Hgeidx %EQgengeidx])".
      iDestruct (OmoAuth_OmoSnapOmo with "Hγge●2 Hγge◯") as %PRE.
      eapply lookup_omo_mono in Hgeidx as Hgeidx'; [|done].
      apply lookup_omo_lt_Some in Hgeidx' as LT.
      iPureIntro. lia. }

    (* Prepare `SeenSlot` resource needed as a precondition of `slot_read_value_spec` *)
    iAssert (∃ vs2, sbs.(SeenSlot) γsb lBag slot (idx - 1)%nat vs2 ∗
      ⌜ match hfen.(slot_obs) !! (idx - 1)%nat with
        | Some vs => vs2 = vs
        | None => True
        end ⌝)%I with "[-]" as (vs2) "[#SeenSlot %EQvs2]".
    { destruct (hfen.(slot_obs) !! (idx - 1)%nat) as [vs|] eqn:Hpidx.
      - iDestruct "HFOhfen" as "[_ BIG]".
        iDestruct (big_sepM_lookup with "BIG") as "H"; [exact Hpidx|].
        iDestruct "H" as (?) "SeenSlot".
        iDestruct (sbs.(SlotBag_SeenSlot) with "Hγsb●2 SeenSlot") as %[H _].
        iDestruct (sbs.(SlotBag_prefix) with "Hγsb●2 SeenSlotList") as %PRE.
        eapply prefix_lookup_inv in H; [..|exact PRE]; [|by rewrite Hslot].
        rewrite Hslot in H. inversion H. subst slot0. clear H.
        iExists _. iFrame "SeenSlot". done.
      - iDestruct (sbs.(SeenSlotList_SeenSlot) with "SeenSlotList") as "SeenSlot"; [exact Hslot|].
        iDestruct "SeenSlot" as (?) "SeenSlot". iExists _. iFrame "SeenSlot". }

    wp_apply (sbs.(slot_read_value_spec) with "[$Hγsb●2 $SeenSlot]"); [solve_ndisj|].
    iIntros (vs2' n2 ov2 V2) "((%sbvmap2slot & %vs2'n2 & %CONDn2) & Hγsb●2 & #⊒V2)".

    destruct ov2 as [v2|]; first destruct (decide (v2 = e)) as [->|NEQv2].
    - (* Case 1: Read `e` from slot. This means the guard is actiated at the epoch `e`. Proceed to next iteration *)
      iDestruct (sbs.(SlotBag_prefix) with "Hγsb●2 SeenSlotList") as %PREsslist1slist2.
      iAssert (|==> ⎡ mono_nats_lb γe_nums {[sid (idx - 1)]} e ⎤ ∗
        SlotInfos γV γtok γeh γe_nums γfen slist2 sbvmap2 ge2 ∗
        ⎡ mono_list_auth_own γfen 1 Hfen2 ⎤)%I with "[SI2 Hγfen●2]" as ">(#Hγe_nums◯ & SI2 & Hγfen●2)".
      { iDestruct "SI2" as (reclaimable2) "(SI2a & #Hγe_nums◯ & SI2c & SI2d & SI2e)".

        destruct (decide (e = ge2)) as [->|NEQe]; last first.
        { iDestruct (mono_nats_lb_le e with "Hγe_nums◯") as "Hγe_nums◯'"; [lia|].
          iDestruct (mono_nats_lb_subseteq _ _ {[sid (idx - 1)]} with "Hγe_nums◯'") as "Hγe_nums◯''"; [set_solver-|].
          iModIntro. iFrame "Hγe_nums◯'' Hγfen●2".
          iExists _. iFrame. iFrame "Hγe_nums◯". }

        eapply prefix_lookup_Some in Hslot as Hslot'; [|exact PREsslist1slist2].
        iDestruct (big_sepL_lookup_acc with "SI2e") as "[Inner SI2e]"; [exact Hslot'|].
        iMod (SlotInfosInner_mono_nats_lb_latest with "Inner IDXfidx Hγfen●2 HFMono2")
          as "(#Hγe_nums◯' & Inner & Hγfen●2)"; [lia|..].
        { intros vs vs' Hvs Hvs'. rewrite Hvs' in EQvs2. subst vs'.
          rewrite sbvmap2slot in Hvs. inversion Hvs. subst vs. clear Hvs.
          exists n2. split; [lia|]. right. rewrite list_lookup_fmap vs2'n2. done. }

        iDestruct ("SI2e" with "Inner") as "SI2e".
        iModIntro. iFrame "Hγe_nums◯' Hγfen●2".
        iExists _. iFrame. iFrame "Hγe_nums◯". }

      iDestruct (sbs.(SlotBag_snap) with "Hγsb●2") as "#Hγsb◯2@pidx".
      { eapply prefix_lookup_Some; [|exact PREsslist1slist2]. exact Hslot. } { done. }

      (* Close the invariant *)
      iMod ("Inv_close" with "[Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
        Hγav●2 Hγfen●2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2]") as "_".
      { repeat iExists _. iFrame "Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
          Hγav●2 Hγfen●2 ARE2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2".
        iFrame "HFR2 HFMono2 SRI@Vbrcu GEMI2". iPureIntro. split_and!; try done. }

      iModIntro. wp_pures. rewrite bool_decide_true; [|lia].
      wp_pures. rewrite bool_decide_false; last first.
      { unfold not. intros H. rewrite bool_decide_true in H; [|done]. done. }
      wp_pure _ credit:"£". wp_pures. rewrite -[Z.to_nat 0]/(0%nat). wp_bind (!ʳˡˣ _)%E.

      (* Inv access 3: read next field of slot *)
      Local Opaque RcuDomainInternal.
      iInv "Inv" as "H" "Inv_close".
      Local Transparent RcuDomainInternal.
      iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
      iDestruct "H" as (?????????????????? info3 ptrs3 sbvmap3 slist3 rL3 ehist3
        gehist3 MaV3 Hfen3 Eg3 omog3 mog3 Vbg3) "H".
      iDestruct "H" as "(%Hγd' & Hγinfo●3 & Hγptrs●3 & Hγeh●3 & H)".
      iDestruct "H" as "(Hγgeh●3 & %EQlengehist3 & Hγrs●3 & Hγav●3 & %EQdomMaV3 & #ARE3 & Hγsb●3 & H)".
      iDestruct "H" as "(Hγrl●3 & (Hγfen●3 & #HFMono3 & #HFR3) & GEI3 & SI3 & UF3 & %Subehist3info3 & H)".
      iDestruct "H" as "([%VALlenehist3 %EQlenomog3] & Hγge●3 & d₂↦ & #GEMI3 & d↦ & d₁↦ & _ & H)".
      iDestruct "H" as "(API3 & RecInfo3 & BIG_rL3 & %COND_info3_ptrs3)".
      smr.helpers.encode.encode_agree Hγd.
      set R3 := fold_hist ehist3.
      set ge3 := length ehist3 - 1.

      wp_apply (sbs.(slot_read_next_spec) with "[$Hγsb●3 $SeenSlotList]"); [solve_ndisj|exact Hslot|].
      iIntros "Hγsb●3".

      (* Close the invariant *)
      iMod ("Inv_close" with "[Hγinfo●3 Hγptrs●3 Hγeh●3 Hγgeh●3 Hγrs●3 Hγsb●3 Hγrl●3
        Hγav●3 Hγfen●3 GEI3 SI3 UF3 Hγge●3 d₂↦ d↦ d₁↦ API3 RecInfo3 BIG_rL3]") as "_".
      { repeat iExists _. iFrame "Hγinfo●3 Hγptrs●3 Hγeh●3 Hγgeh●3 Hγrs●3 Hγsb●3 Hγrl●3
          Hγav●3 Hγfen●3 ARE3 GEI3 SI3 UF3 Hγge●3 d₂↦ d↦ d₁↦ API3 RecInfo3 BIG_rL3".
        iFrame "HFR3 HFMono3 SRI@Vbrcu GEMI3". iPureIntro. split_and!; try done. }

      (* Construct the loop invariant for the next iteration with idx ← idx-1 *)
      iAssert (@{V1 ⊔ V2} may_advance_loop_inv (idx - 1) γsb γe_nums lBag sslist1 hfen e)%I with "[-]" as "#LInv'@V1V2".
      { iSplitL.
        - iApply view_at_objective_iff.
          iDestruct "LInv@V1" as "[Hγe_nums◯' _]".
          iEval (rewrite view_at_objective_iff) in "Hγe_nums◯'".
          iCombine "Hγe_nums◯' Hγe_nums◯" as "H".

          rewrite -mono_nats_lb_union; last first.
          { rewrite /sids_from /sids_to disjoint_singleton_r. unfold not. intros H.
            rewrite elem_of_difference in H. destruct H as [_ H]. apply H.
            rewrite elem_of_list_to_set elem_of_list_fmap.
            eexists. split; [done|]. apply elem_of_seq. lia. }

          rewrite (_: sids_from idx = sids_from (S (idx - 1))); last first.
          { rewrite (_: S (idx - 1) = idx); [|lia]. done. }
          rewrite -sids_from_S. iFrame "H".
        - erewrite drop_S; [|done]. simpl. rewrite (_: S (idx - 1) = idx); [|lia]. iSplitL.
          + iExists vs2',n2,V2. rewrite Nat.add_0_r. iFrame "Hγsb◯2@pidx".
            iSplitR. { iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. clear. solve_lat. }
            iPureIntro. split_and!.
            * rewrite list_lookup_fmap vs2'n2. done.
            * rewrite list_lookup_fmap vs2'n2. by right.
            * intros vs Hvs. rewrite Hvs in EQvs2. subst vs. lia.
          + iDestruct "LInv@V1" as "[_ H]". iApply (view_at_mono with "H"); [solve_lat|].
            iIntros "BIG". iApply (big_sepL_impl with "BIG"). iModIntro.
            iIntros (si' slot' Hslot') "H".
            rewrite (_: idx - 1 + S si' = idx + si'); [|lia]. iFrame "H". }
      iCombine "⊒V1 ⊒V2" as "⊒V1V2". rewrite monPred_in_view_op.

      iModIntro. wp_let.
      iApply ("IH" with "[] HΦ ⊒V1V2 LInv'@V1V2"). iPureIntro. lia.
    - (* Case 2: Read v2 (≠ e) from the slot. `may_advance` fails and we finish the loop here *)
      iAssert (⎡ mono_nats_lb γe_nums ⊤ (e - 1) ⎤)%I with "[-]" as "#Hγe_nums◯".
      { iDestruct "SI2" as (?) "(_ & H & _)".
        iDestruct (mono_nats_lb_le (e - 1) with "H") as "H'"; [lia|].
        iFrame "H'". }

      (* Close the invariant *)
      iMod ("Inv_close" with "[Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
        Hγav●2 Hγfen●2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2]") as "_".
      { repeat iExists _. iFrame "Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
          Hγav●2 Hγfen●2 ARE2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2".
        iFrame "HFR2 HFMono2 SRI@Vbrcu GEMI2". iPureIntro. split_and!; try done. }

      iModIntro. wp_pures. rewrite bool_decide_true; [|lia].
      wp_pures. rewrite bool_decide_true; last first.
      { rewrite bool_decide_false; [|lia]. done. } wp_pures.

      iApply ("HΦ" $! _ V2). iFrame "⊒V2 Hγe_nums◯".
    - (* Case 3: Read (-1) from slot. This means guard is not active. Proceed to next iteration *)
      iDestruct (sbs.(SlotBag_prefix) with "Hγsb●2 SeenSlotList") as %PREsslist1slist2.
      iAssert (|==> ⎡ mono_nats_lb γe_nums {[sid (idx - 1)]} e ⎤ ∗
        SlotInfos γV γtok γeh γe_nums γfen slist2 sbvmap2 ge2 ∗
        ⎡ mono_list_auth_own γfen 1 Hfen2 ⎤)%I with "[SI2 Hγfen●2]" as ">(#Hγe_nums◯ & SI2 & Hγfen●2)".
      { iDestruct "SI2" as (reclaimable2) "(SI2a & #Hγe_nums◯ & SI2c & SI2d & SI2e)".

        destruct (decide (e = ge2)) as [->|NEQe]; last first.
        { iDestruct (mono_nats_lb_le e with "Hγe_nums◯") as "Hγe_nums◯'"; [lia|].
          iDestruct (mono_nats_lb_subseteq _ _ {[sid (idx - 1)]} with "Hγe_nums◯'") as "Hγe_nums◯''"; [set_solver-|].
          iModIntro. iFrame "Hγe_nums◯'' Hγfen●2".
          iExists _. iFrame. iFrame "Hγe_nums◯". }

        eapply prefix_lookup_Some in Hslot as Hslot'; [|exact PREsslist1slist2].
        iDestruct (big_sepL_lookup_acc with "SI2e") as "[Inner SI2e]"; [exact Hslot'|].
        iMod (SlotInfosInner_mono_nats_lb_latest with "Inner IDXfidx Hγfen●2 HFMono2")
          as "(#Hγe_nums◯' & Inner & Hγfen●2)"; [lia|..].
        { intros vs vs' Hvs Hvs'. rewrite Hvs' in EQvs2. subst vs'.
          rewrite sbvmap2slot in Hvs. inversion Hvs. subst vs. clear Hvs.
          exists n2. split; [lia|]. left. rewrite list_lookup_fmap vs2'n2. done. }

        iDestruct ("SI2e" with "Inner") as "SI2e".
        iModIntro. iFrame "Hγe_nums◯' Hγfen●2".
        iExists _. iFrame. iFrame "Hγe_nums◯". }

      iDestruct (sbs.(SlotBag_snap) with "Hγsb●2") as "#Hγsb◯2@pidx".
      { eapply prefix_lookup_Some; [|exact PREsslist1slist2]. exact Hslot. } { done. }

      (* Close the invariant *)
      iMod ("Inv_close" with "[Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
        Hγav●2 Hγfen●2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2]") as "_".
      { repeat iExists _. iFrame "Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
          Hγav●2 Hγfen●2 ARE2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2".
        iFrame "HFR2 HFMono2 SRI@Vbrcu GEMI2". iPureIntro. split_and!; try done. }

      iModIntro. wp_pures. rewrite bool_decide_false; [|lia].
      wp_pure _ credit:"£". wp_pures. rewrite -[Z.to_nat 0]/(0%nat). wp_bind (!ʳˡˣ _)%E.

      (* Inv access 3: read next field of slot *)
      Local Opaque RcuDomainInternal.
      iInv "Inv" as "H" "Inv_close".
      Local Transparent RcuDomainInternal.
      iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
      iDestruct "H" as (?????????????????? info3 ptrs3 sbvmap3 slist3 rL3 ehist3
        gehist3 MaV3 Hfen3 Eg3 omog3 mog3 Vbg3) "H".
      iDestruct "H" as "(%Hγd' & Hγinfo●3 & Hγptrs●3 & Hγeh●3 & H)".
      iDestruct "H" as "(Hγgeh●3 & %EQlengehist3 & Hγrs●3 & Hγav●3 & %EQdomMaV3 & #ARE3 & Hγsb●3 & H)".
      iDestruct "H" as "(Hγrl●3 & (Hγfen●3 & #HFMono3 & #HFR3) & GEI3 & SI3 & UF3 & %Subehist3info3 & H)".
      iDestruct "H" as "([%VALlenehist3 %EQlenomog3] & Hγge●3 & d₂↦ & #GEMI3 & d↦ & d₁↦ & _ & H)".
      iDestruct "H" as "(API3 & RecInfo3 & BIG_rL3 & %COND_info3_ptrs3)".
      smr.helpers.encode.encode_agree Hγd.
      set R3 := fold_hist ehist3.
      set ge3 := length ehist3 - 1.

      wp_apply (sbs.(slot_read_next_spec) with "[$Hγsb●3 $SeenSlotList]"); [solve_ndisj|exact Hslot|].
      iIntros "Hγsb●3".

      (* Close the invariant *)
      iMod ("Inv_close" with "[Hγinfo●3 Hγptrs●3 Hγeh●3 Hγgeh●3 Hγrs●3 Hγsb●3 Hγrl●3
        Hγav●3 Hγfen●3 GEI3 SI3 UF3 Hγge●3 d₂↦ d↦ d₁↦ API3 RecInfo3 BIG_rL3]") as "_".
      { repeat iExists _. iFrame "Hγinfo●3 Hγptrs●3 Hγeh●3 Hγgeh●3 Hγrs●3 Hγsb●3 Hγrl●3
          Hγav●3 Hγfen●3 ARE3 GEI3 SI3 UF3 Hγge●3 d₂↦ d↦ d₁↦ API3 RecInfo3 BIG_rL3".
        iFrame "HFR3 HFMono3 SRI@Vbrcu GEMI3". iPureIntro. split_and!; try done. }

      (* Construct the loop invariant for the next iteration with idx ← idx-1 *)
      iAssert (@{V1 ⊔ V2} may_advance_loop_inv (idx - 1) γsb γe_nums lBag sslist1 hfen e)%I with "[-]" as "#LInv'@V1V2".
      { iSplitL.
        - iApply view_at_objective_iff.
          iDestruct "LInv@V1" as "[Hγe_nums◯' _]".
          iEval (rewrite view_at_objective_iff) in "Hγe_nums◯'".
          iCombine "Hγe_nums◯' Hγe_nums◯" as "H".

          rewrite -mono_nats_lb_union; last first.
          { rewrite /sids_from /sids_to disjoint_singleton_r. unfold not. intros H.
            rewrite elem_of_difference in H. destruct H as [_ H]. apply H.
            rewrite elem_of_list_to_set elem_of_list_fmap.
            eexists. split; [done|]. apply elem_of_seq. lia. }

          rewrite (_: sids_from idx = sids_from (S (idx - 1))); last first.
          { rewrite (_: S (idx - 1) = idx); [|lia]. done. }
          rewrite -sids_from_S. iFrame "H".
        - erewrite drop_S; [|done]. simpl. rewrite (_: S (idx - 1) = idx); [|lia]. iSplitL.
          + iExists vs2',n2,V2. rewrite Nat.add_0_r. iFrame "Hγsb◯2@pidx".
            iSplitR. { iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. clear. solve_lat. }
            iPureIntro. split_and!.
            * rewrite list_lookup_fmap vs2'n2. done.
            * rewrite list_lookup_fmap vs2'n2. by left.
            * intros vs Hvs. rewrite Hvs in EQvs2. subst vs. lia.
          + iDestruct "LInv@V1" as "[_ H]". iApply (view_at_mono with "H"); [solve_lat|].
            iIntros "BIG". iApply (big_sepL_impl with "BIG"). iModIntro.
            iIntros (si' slot' Hslot') "H".
            rewrite (_: idx - 1 + S si' = idx + si'); [|lia]. iFrame "H". }
      iCombine "⊒V1 ⊒V2" as "⊒V1V2". rewrite monPred_in_view_op.

      iModIntro. wp_let.
      iApply ("IH" with "[] HΦ ⊒V1V2 LInv'@V1V2"). iPureIntro. lia. }

  (* Iteration finished. Prove the postcondition and finish the proof *)
  rewrite take_0 /=. wp_pures. iApply ("HΦ" $! _ V1). iFrame "⊒V1".
  iDestruct "LInv@V1" as "[Hγe_nums◯ BIG]".
  iEval (rewrite view_at_objective_iff sids_from_0) in "Hγe_nums◯". iFrame "Hγe_nums◯".
  iApply big_sepM_forall. iIntros (si vs Hvs).

  destruct obs1 as [idx|]; [|rewrite CONDobs1 in Hvs; done].
  destruct CONDobs1 as [idxIN UBidx].
  have siIN : si ∈ dom hfen.(slot_obs) by rewrite elem_of_dom.
  apply UBidx in siIN as LEsiidx.

  have [slot Hslot] : is_Some (sslist1 !! si).
  { rewrite lookup_lt_is_Some. lia. }
  iEval (rewrite drop_0 big_sepL_lookup; [|exact Hslot]) in "BIG".
  iDestruct "BIG" as (vs' i V) "(SeenSlot & ⊒V@V1 & %H1 & %H2 & %H3)".
  iEval (rewrite view_at_unfold monPred_at_in) in "⊒V@V1".
  iDestruct "⊒V@V1" as %LeVV1.
  iEval (rewrite view_at_objective_iff (_: 0 + si = si); [|lia]) in "SeenSlot".
  rewrite (_: 0 + si = si) in H3; [|lia].
  apply H3 in Hvs as H4.

  repeat iExists _. iSplitL.
  { iDestruct "SeenSlot" as (?) "SeenSlot". repeat iExists _. iFrame "SeenSlot". }
  iPureIntro. split_and!; try done.
Qed.

(* Specification of `try_advance`, which tries to advance the global timestamp and returns the global timestamp *)
Lemma try_advance_spec :
  ∀ γd d tid,
  RcuDomain N sbs rls γd d -∗
  {{{ True }}}
    try_advance [ #d] @ tid; ⊤
  {{{ (e : nat) ehistF gehistF γsb γrl γtok γinfo γptrs γeh γgeh γrs γU γV γR γe_nums γfen γge γges γav (lBag rList : loc), RET #e;
      ⌜ encode_wrapper γd γsb γrl γtok γinfo γptrs γeh γgeh γrs γU γV γR γe_nums γfen γge γges γav d lBag rList ⌝ ∗
      (* Guarantees observation of events in finalized epochs *)
      epoch_history_finalized γeh ehistF ∗
      epoch_history_finalized γgeh gehistF ∗
      ⌜ e = (length ehistF + 1)%nat ∧ length gehistF = length ehistF ⌝ }}}.
Proof.
  intros. iIntros "#D". iIntros (Φ) "!> _ HΦ".
  wp_pure _ credit:"£". wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_bind (!ʳˡˣ _)%E.
  iDestruct "D" as (?) "[⊒Vbrcu Inv]".

  (* Inv access 1: read global epoch *)
  Local Opaque RcuDomainInternal.
  iInv "Inv" as "H" "Inv_close".
  Local Transparent RcuDomainInternal.
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?????????????????? info1 ptrs1 sbvmap1 slist1 rL1 ehist1
    gehist1 MaV1 Hfen1 Eg1 omog1 mog1 Vbg1) "H".
  iDestruct "H" as "(%Hγd & Hγinfo●1 & Hγptrs●1 & Hγeh●1 & H)".
  iDestruct "H" as "(Hγgeh●1 & %EQlengehist1 & Hγrs●1 & Hγav●1 & %EQdomMaV1 & #ARE1 & Hγsb●1 & H)".
  iDestruct "H" as "(Hγrl●1 & (Hγfen●1 & #HFMono1 & #HFR1) & GEI1 & SI1 & UF1 & %Subehist1info1 & H)".
  iDestruct "H" as "([%VALlenehist1 %EQlenomog1] & Hγge●1 & d₂↦ & #GEMI1 & d↦ & d₁↦ & #SRI@Vbrcu & H)".
  iDestruct "H" as "(API1 & RecInfo1 & BIG_rL1 & %COND_info1_ptrs1)".
  set R1 := fold_hist ehist1.
  set ge1 := length ehist1 - 1.

  iDestruct (view_at_elim with "⊒Vbrcu SRI@Vbrcu") as "SRI".
  iDestruct "SRI" as "(_ & _ & ⊒Mγge0)".

  iDestruct (OmoSnapOmo_get with "Hγge●1") as "#Hγge◯1".
  wp_apply (append_only_loc_relaxed_read with "[$Hγge●1 $d₂↦ $⊒Mγge0 $⊒Vbrcu]"); [solve_ndisj|].
  iIntros (el1 genl1 vl1 Vl1 V1 eVl1 eVln1)
    "(Pures & Hγge●1 & _ & #UBl1 & #el1✓eVl1 & #eln1✓eVln1 & #el1=eln1 & #⊒V1 & #▽⊒Vl1 & #⊒Mγge1@V1 & d₂↦)".
  iDestruct "Pures" as %(Eqgenl1 & eVl1EV & LeVbrcuV1 & eVln1EV & eVln1SYNC).

  iAssert (⌜ vl1 = #(genl1 + 3)%nat ⌝)%I with "[-]" as %->.
  { iDestruct (big_sepL_lookup with "GEMI1") as "H"; [exact Eqgenl1|].
    iDestruct "H" as (????) "(EINFO & _ & _ & [%EV _])".
    iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
    rewrite eVl1EV in EV. inversion EV. done. }

  (* Close the invariant *)
  iMod ("Inv_close" with "[Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
    Hγav●1 Hγfen●1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1]") as "_".
  { repeat iExists _. iFrame "Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
      Hγav●1 Hγfen●1 ARE1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1". rewrite omo_insert_r_write_op omo_insert_r_length.
    iFrame "HFR1 HFMono1 SRI@Vbrcu GEMI1". iPureIntro. split_and!; try done. }

  iModIntro. wp_pure _ credit:"£". wp_pures. wp_bind FenceSC.

  (* Inv access 2: SC fence for RAW synchronization *)
  Local Opaque RcuDomainInternal.
  iInv "Inv" as "H" "Inv_close".
  Local Transparent RcuDomainInternal.
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?????????????????? info2 ptrs2 sbvmap2 slist2 rL2 ehist2
    gehist2 MaV2 Hfen2 Eg2 omog2 mog2 Vbg2) "H".
  iDestruct "H" as "(%Hγd' & Hγinfo●2 & Hγptrs●2 & Hγeh●2 & H)".
  iDestruct "H" as "(Hγgeh●2 & %EQlengehist2 & Hγrs●2 & Hγav●2 & %EQdomMaV2 & #ARE2 & Hγsb●2 & H)".
  iDestruct "H" as "(Hγrl●2 & (Hγfen●2 & #HFMono2 & #HFR2) & GEI2 & SI2 & UF2 & %Subehist2info2 & H)".
  iDestruct "H" as "([%VALlenehist2 %EQlenomog2] & Hγge●2 & d₂↦ & #GEMI2 & d↦ & d₁↦ & _ & H)".
  iDestruct "H" as "(API2 & RecInfo2 & BIG_rL2 & %COND_info2_ptrs2)".
  smr.helpers.encode.encode_agree Hγd.
  set R2 := fold_hist ehist2.
  set ge2 := length ehist2 - 1.

  iDestruct (OmoSnapOmo_get with "Hγge●2") as "#Hγge◯2".
  iDestruct (OmoAuth_OmoEq_r with "Hγge●2 el1=eln1") as %[geidx2 Hgeidx2].
  iDestruct (OmoEview_mono_obj _ _ {[length Eg1]} with "⊒Mγge1@V1") as "⊒Mγge1'@V1"; [set_solver-..|].
  iDestruct (view_at_elim with "⊒V1 ⊒Mγge1'@V1") as "⊒Mγge1".

  iAssert (⌜ gen_of geidx2 = genl1 ⌝)%I with "[-]" as %EQgengeidx2.
  { iDestruct (OmoAuth_OmoSnapOmo with "Hγge●2 Hγge◯1") as %PRE.
    rewrite -lookup_omo_wr_event in Eqgenl1.
    eapply lookup_omo_mono in Eqgenl1 as Eqgenl1'; [|done].
    iDestruct (OmoEq_Eq with "Hγge●2 el1=eln1") as %EQ; [done..|].
    simpl in EQ. iPureIntro. done. }

  (* Acquire the message view of the global epoch message we've previously read with relaxed ordering *)
  wp_apply (wp_sc_fence_acq_elim with "▽⊒Vl1"); [solve_ndisj|].

  (* Apply main SC fence rule coupled with fence history *)
  wp_apply (Fence_SC_hist sbs (gen_of geidx2 + 3) None with "[$Hγfen●2 $HFR2 $HFMono2 $⊒Mγge1 $Hγge◯2]"); [solve_ndisj|..].
  { iEval (rewrite big_sepM_empty). iSplitL; [|done].
    iExists geidx2. iPureIntro. split; [done|]. simpl. lia. }
  iIntros (hfen2) "((Hγfen●2 & #HFMono2' & #HFR2') & #HFOhfen2 & [%CONDhfen2 _]) #⊒Vl1".
  iDestruct (mono_list_lb_own_get with "Hγfen●2") as "#Hγfen◯2".

  (* Prepare for the next non-atomic load *)
  iAssert (@{Vbrcu} (∃ q, (d >> 0) ↦{q} #lBag) ∗ (∃ q, (d >> 0) ↦{q} #lBag))%I with "[d↦]" as "[d↦ [%q2 d↦']]".
  { iDestruct "d↦" as (?) "[d↦ d↦']". iDestruct (view_at_elim with "⊒Vbrcu d↦'") as "d↦'".
    iSplitL "d↦"; iExists _; iFrame. }

  (* Close the invariant *)
  iMod ("Inv_close" with "[Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
    Hγav●2 Hγfen●2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2]") as "_".
  { repeat iExists _. iFrame "Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
      Hγav●2 Hγfen●2 ARE2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2".
    iFrame "HFR2' HFMono2' SRI@Vbrcu GEMI2". iPureIntro. split_and!; try done. }

  iModIntro. wp_pure _ credit:"£". wp_pures. rewrite shift_0. wp_read. wp_let. iClear "d↦'".
  iDestruct (mono_list_idx_own_get (length Hfen2) with "Hγfen◯2") as "IDXfidx2".
  { rewrite lookup_app_1_eq. done. }

  (* Apply `may_advance_spec` *)
  wp_apply (may_advance_spec with "[] IDXfidx2 HFOhfen2 [//]").
  { done. } { lia. } { iExists _. iFrame "⊒Vbrcu Inv". }
  iIntros (b3 V3) "(#⊒V3 & #Hγe_nums◯3 & #CASEb3)".

  (* `b3`: Is `may_advance_spec` successful? *)
  destruct b3; last first.
  { (* `may_advance` failed. We just return the epoch value we read previously without incrementing it *)
    wp_pures.

    iDestruct (big_sepL_lookup with "GEMI1") as "H"; [exact Eqgenl1|].
    iDestruct "H" as (????) "(EINFO & [eGf@Vl1 geGf@Vl1] & _ & (%EV & %EQ1 & %EQ2))".
    iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
    rewrite eVl1EV in EV. inversion EV. subst Vm. clear EV.
    iDestruct (view_at_elim with "⊒Vl1 eGf@Vl1") as "eGf".
    iDestruct (view_at_elim with "⊒Vl1 geGf@Vl1") as "geGf".

    iApply "HΦ". iSplitR; [done|]. iFrame "eGf geGf".
    iPureIntro. lia. }

  (* `may_advance` was successful. Try CAS on global epoch counter to increase the epoch *)
  wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_bind (casʳᵉˡ(_,_,_))%E.
  rewrite (_: Z.of_nat (genl1 + 3) + Z.of_nat 1 = Z.of_nat (genl1 + 4))%Z; [|lia].

  (* Inv access 4 *)
  Local Opaque RcuDomainInternal.
  iInv "Inv" as "H" "Inv_close".
  Local Transparent RcuDomainInternal.
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?????????????????? info4 ptrs4 sbvmap4 slist4 rL4 ehist4
    gehist4 MaV4 Hfen4 Eg4 omog4 mog4 Vbg4) "H".
  iDestruct "H" as "(%Hγd' & Hγinfo●4 & Hγptrs●4 & Hγeh●4 & H)".
  iDestruct "H" as "(Hγgeh●4 & %EQlengehist4 & Hγrs●4 & Hγav●4 & %EQdomMaV4 & #ARE4 & Hγsb●4 & H)".
  iDestruct "H" as "(Hγrl●4 & (Hγfen●4 & #HFMono4 & #HFR4) & GEI4 & SI4 & UF4 & %Subehist4info4 & H)".
  iDestruct "H" as "([%VALlenehist4 %EQlenomog4] & Hγge●4 & d₂↦ & #GEMI4 & d↦ & d₁↦ & _ & H)".
  iDestruct "H" as "(API4 & RecInfo4 & BIG_rL4 & %COND_info4_ptrs4)".
  smr.helpers.encode.encode_agree Hγd.
  set R4 := fold_hist ehist4.
  set ge4 := length ehist4 - 1.

  iDestruct (fence_epoch_bound with "[] Hγfen●4 Hγge●4 HFR4") as %CONDhfen2_4.
  { iDestruct (mono_list_idx_own_get (length Hfen2) with "Hγfen◯2") as "IDX".
    { rewrite lookup_app_1_eq. done. } iFrame "IDX". }

  iDestruct (big_sepL_lookup with "GEMI1") as "H"; [exact Eqgenl1|].
  iDestruct "H" as (????) "(EINFO & [eGf@Vl1 geGf@Vl1] & _ &
    (%EV & %EQlenehistF & %EQlengehistF))".
  iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
  rewrite eVl1EV in EV. inversion EV. subst Vm. clear EV.
  iDestruct (view_at_elim with "⊒Vl1 eGf@Vl1") as "eGf".
  iDestruct (view_at_elim with "⊒Vl1 geGf@Vl1") as "geGf".

  iAssert (⌜ ehistF = take (genl1 + 2) ehist4 ⌝)%I with "[-]" as %->.
  { iDestruct (epoch_history_finalized_prefix with "Hγeh●4 eGf") as %PRE.
    eapply (prefix_weak_total _ (take (genl1 + 2) ehist4)) in PRE as CASE; last first.
    { rewrite (_: take (genl1 + 2) ehist4 = take (genl1 + 2) (take (length ehist4 - 2) ehist4)); last first.
      { rewrite take_take Nat.min_l; [|lia]. done. }
      apply prefix_take. }
    destruct CASE as [PRE'|PRE']; iPureIntro; [|symmetry];
    (eapply prefix_length_eq; [done|]); rewrite take_length; lia. }

  iAssert (⌜ gehistF = take (genl1 + 2) gehist4 ⌝)%I with "[-]" as %->.
  { iDestruct (epoch_history_finalized_prefix with "Hγgeh●4 geGf") as %PRE.
    eapply (prefix_weak_total _ (take (genl1 + 2) gehist4)) in PRE as CASE; last first.
    { rewrite (_: take (genl1 + 2) gehist4 = take (genl1 + 2) (take (length gehist4 - 2) gehist4)); last first.
      { rewrite take_take Nat.min_l; [|lia]. done. }
      apply prefix_take. }
    destruct CASE as [PRE'|PRE']; iPureIntro; [|symmetry];
    (eapply prefix_length_eq; [done|]); rewrite take_length; lia. }

  (* Construct `epoch_history_finalized` resource from the fact that
     we already got enough view by SC fence and `may_advance` operation *)
  (* Note that we can always construct the resource for the *increased* global epoch
     regardless of the CAS result, since CAS failure means someone else has already advanced the global epoch.
     Hence, the below `iAssert` proves a small lemma that produces `epoch_history_finalized`
     that can be applied in both cases: CAS success or failure. *)
  iAssert (□ (∀ ehist4' gehist4' ge4',
    ⌜ if decide (ge4 = genl1 + 3)%nat
    then ehist4' = ehist4 ++ [∅] ∧ gehist4' = gehist4 ++ [∅] (* CAS success case *)
    else ehist4' = ehist4 ∧ gehist4' = gehist4 ⌝ -∗ (* CAS failure case *)
    epoch_history_auth γeh ehist4' -∗
    epoch_history_auth γgeh gehist4' -∗
    ⎡ mono_list_auth_own γfen 1 Hfen4 ⎤ -∗
    sbs.(SlotBag) γsb lBag sbvmap4 slist4 -∗
    SlotInfos γV γtok γeh γe_nums γfen slist4 sbvmap4 ge4' -∗
    GhostEpochInformations sbs γsb γV γeh γgeh γe_nums lBag ge4 slist4 sbvmap4 -∗
    ∃ ehistF gehistF,
      epoch_history_finalized γeh ehistF ∗ epoch_history_finalized γgeh gehistF ∗
      ⌜ length ehistF = (genl1 + 3)%nat ∧ length gehistF = (genl1 + 3)%nat ⌝))%I
    with "[]" as "#GETfinalized".
  { iModIntro. iIntros (ehist4' gehist4' ge4' CASEEQ) "Hγeh●4 Hγgeh●4 Hγfen●4 Hγsb●4 SI4 GEI4".
    iDestruct "SI4" as (reclaimable4) "(SI4a & SI4b & SI4c & SI4d & SI4e)".

    iDestruct (epoch_history_finalized_prefix with "Hγgeh●4 geGf") as %PREgehistF.
    apply prefix_length in PREgehistF as LElengehistF.
    rewrite take_length Nat.min_l in LElengehistF; [|lia].

    (* Now extend `epoch_history_finalized` to one more generation using the observation from `may_advance` *)
    iAssert (⎡ mono_list_auth_own γfen 1 Hfen4 ⎤ ∗ sbs.(SlotBag) γsb lBag sbvmap4 slist4 ∗
      epoch_history_guards γeh (genl1 + 2) (length slist4) ∗
      epoch_history_guards γgeh (genl1 + 2) (length slist4) ∗
      [∗ list] si↦slot ∈ slist4, epoch_history_guard γeh (genl1 + 2) si ∗
        epoch_history_guard γgeh (genl1 + 2) si)%I
      with "[Hγfen●4 Hγsb●4 SI4e GEI4]" as "(Hγfen●4 & Hγsb●4 & eGs & geGs & BIGguard)".
    { iDestruct "GEI4" as "(GEI4a & GEI4b & GEI4c & GEI4d)".
      destruct (decide (genl1 + 2 = ge4 - 1)) as [EQSSgenl1pge4|NEQSSgenl1pge4].
      - rewrite -EQSSgenl1pge4.
        iDestruct "GEI4b" as "(_ & eGs & geGs & BIG)". iFrame "eGs geGs".
        iCombine "SI4e BIG" as "BIG". iEval (rewrite -big_sepL_sep) in "BIG".

        iDestruct (big_sepL_impl_res _
          (⎡ mono_list_auth_own γfen 1 Hfen4 ⎤ ∗ sbs.(SlotBag) γsb lBag sbvmap4 slist4)%I
          with "[$Hγfen●4 $Hγsb●4] BIG []") as "[Res BIG]"; [|iFrame "BIG Res"].
        iModIntro. iIntros (si slot slist4si) "[Hγfen●4 Hγsb●4] [SIinner GEMinner]".
        iDestruct "SIinner" as (???) "((%sbvmap4slot & %Nvs & %INCview & %INCepoch & %UBge4) &
          #SMI & si↦γV & si↦γV' & CASE_Aflag)".
        iDestruct "GEMinner" as (Aflag') "[si↦γV'' CASE_Aflag']".

        destruct Aflag'.
        { (* There cannot be active guard at epoch `genl1 + 2` *)
          iExFalso. destruct Aflag; last first.
          { iCombine "si↦γV si↦γV'" as "si↦γV".
            iEval (rewrite ghost_vars2_union_1; [|set_solver-]) in "si↦γV".
            rewrite top_diff_join_again.
            iDestruct (ghost_vars2_agree with "si↦γV si↦γV''") as %EQ; [set_solver-..|done]. }
          iDestruct "CASE_Aflag'" as (vs') "[[%sbvmap4slot' %LASTvs] Hγe_nums●]".
          rewrite sbvmap4slot in sbvmap4slot'. inversion sbvmap4slot'. subst vs'. clear sbvmap4slot'.
          iDestruct "CASE_Aflag" as (ehistF' fidx' hfen') "(_ & _ & Hγe_nums●' & #IDXfidx' & (_ & -> & %hfen'si & %EQgenhfen'))".
          iDestruct (mono_nats_auth_agree with "Hγe_nums● Hγe_nums●'") as %EQlenehistF'; [set_solver-|].

          (* Use monotonicity of fence history to derive contradiction *)
          set fidx := length Hfen2.
          iDestruct (mono_list_idx_own_get fidx with "Hγfen◯2") as "IDXfidx".
          { rewrite lookup_app_1_eq. done. }
          iDestruct (fence_is_lt with "IDXfidx' IDXfidx Hγfen●4 HFMono4") as %LTfidx'fidx; [lia|].
          iDestruct (fence_history_monotone with "IDXfidx' IDXfidx Hγfen●4 HFMono4") as %[_ COND]; [done|].
          apply COND in hfen'si as H.
          destruct H as (vs' & hfen2si & PREvsvs').

          iDestruct (big_sepM_lookup with "CASEb3") as "H"; [exact hfen2si|].
          iDestruct "H" as (vs'' i V') "[SeenSlot (%LEi & %vs''i & _ & %CASEi)]".
          iDestruct "SeenSlot" as (slot') "SeenSlot".
          iDestruct (SlotBag_SeenSlot_obj' with "Hγsb●4 SeenSlot") as %H.
          destruct H as [slist4si' (vs''' & sbvmap4slot' & PREvs''vs''')].
          rewrite slist4si in slist4si'. inversion slist4si'. subst slot'. clear slist4si'.
          rewrite sbvmap4slot in sbvmap4slot'. inversion sbvmap4slot'. subst vs'''. clear sbvmap4slot'.

          apply prefix_length in PREvsvs' as LElen1.
          apply prefix_length in PREvs''vs''' as LElen2.
          apply lookup_lt_Some in vs''i as LTi. rewrite fmap_length in LTi.
          have EQi : i = length vs - 1 by lia. subst i.
          apply (fmap_prefix fst) in PREvs''vs''' as PRE.

          destruct CASEi as [Hi|Hi]; (eapply prefix_lookup_Some in Hi; [|done]);
          rewrite list_lookup_fmap -last_lookup' -fmap_last LASTvs in Hi; inversion Hi. lia. }

        iDestruct "CASE_Aflag'" as (Vb) "[G@Vb #VbInv]".
        iDestruct "VbInv" as "[-> | CASE]".
        { iDestruct (view_at_mono_2 _  V3 with "G@Vb") as "G"; [done|].
          iDestruct (view_at_elim with "⊒V3 G") as "G".
          iFrame "Hγfen●4 Hγsb●4 G". }

        iDestruct "CASE" as (vs') "[SeenSlot (%i & %Hi & %HSi)]".
        iDestruct (SlotBag_SeenSlot_obj' with "Hγsb●4 SeenSlot") as %H.
        destruct H as [_ (vs'' & sbvmap4slot' & PREvs'vs)].
        rewrite sbvmap4slot in sbvmap4slot'. inversion sbvmap4slot'. subst vs''. clear sbvmap4slot'.
        apply (fmap_prefix fst) in PREvs'vs as fstPREvs'vs.
        eapply prefix_lookup_Some in Hi as Hi'; [|done].
        eapply prefix_lookup_Some in HSi as HSi'; [|done].
        apply lookup_lt_Some in HSi' as LTSi.

        have [[x Vb'] Hi''] : is_Some (vs !! i).
        { rewrite lookup_lt_is_Some. lia. }
        rewrite list_lookup_fmap Hi'' in Hi'. inversion Hi'. subst x. clear Hi'. rename Hi'' into Hi'.

        iDestruct (big_sepL2_lookup _ _ _ i with "SMI") as "H".
        { rewrite lookup_take_Some. split; [done|]. lia. }
        { rewrite lookup_drop (_: 1 + i = S i); [|lia]. done. }
        iDestruct "H" as (????) "[[%EQ1 %EQ2] H]".
        inversion EQ1. subst v1 V0. clear EQ1.
        inversion EQ2. subst v2 V2. clear EQ2.
        iDestruct "H" as (fidx' hfen') "[IDXfidx' [%LEgenhfen' %Hfen'obs]]".

        set fidx := length Hfen2.
        iDestruct (mono_list_idx_own_get fidx with "Hγfen◯2") as "IDXfidx".
        { rewrite lookup_app_1_eq. done. }
        iDestruct (fence_is_lt with "IDXfidx' IDXfidx Hγfen●4 HFMono4") as %LTfidx'fidx; [lia|].
        iDestruct (fence_history_monotone with "IDXfidx' IDXfidx Hγfen●4 HFMono4") as %[_ COND]; [done|].

        destruct Hfen'obs as (vs'' & hfen'si & EQlenvs'').
        apply COND in hfen'si as H.
        destruct H as (vs''' & hfen2si & PREvs''vs''').

        iDestruct (big_sepM_lookup with "CASEb3") as "H"; [exact hfen2si|].
        iDestruct "H" as (vs'''' i' V') "[[%slot' SeenSlot'] (%LEi' & %vs''''i' & %LeV'V3 & %CASEi')]".
        iDestruct (SlotBag_SeenSlot_obj' with "Hγsb●4 SeenSlot'") as %[slist4si' H].
        rewrite slist4si in slist4si'. inversion slist4si'. subst slot'. clear slist4si'.
        destruct H as (vs0 & sbvmap4slot' & PREvs''''vs).
        rewrite sbvmap4slot in sbvmap4slot'. inversion sbvmap4slot'. subst vs0. clear sbvmap4slot'.

        apply (fmap_prefix fst) in PREvs''''vs as fstPREvs''''vs.
        apply (fmap_prefix snd) in PREvs''''vs as sndPREvs''''vs.
        eapply prefix_lookup_Some in vs''''i' as vs''''i'a; [|done].
        apply prefix_length in PREvs''vs''' as LElen1.
        have LEii' : i ≤ i' by lia.
        destruct (decide (i' = i)) as [->|NEQi'i].
        { destruct CASEi' as [CASE|CASE];
          (eapply prefix_lookup_Some in CASE; [|done]);
          rewrite list_lookup_fmap Hi' in CASE; inversion CASE. lia. }

        have LeVbV' : Vb ⊑ V'.
        { eapply (INCview (S i) i'); [|done|lia].
          rewrite list_lookup_fmap HSi'. done. }

        iDestruct (view_at_mono_2 _ V3 with "G@Vb") as "G@V3"; [solve_lat|].
        iDestruct (view_at_elim with "⊒V3 G@V3") as "G".
        iFrame "Hγfen●4 Hγsb●4 G".
      - iDestruct "GEI4a" as "(_ & _ & GEI4a)".
        iDestruct (big_sepL_lookup _ _ (genl1 + 2) with "GEI4a") as "H".
        { rewrite lookup_seq_lt; [|lia]. rewrite (_: 0 + (genl1 + 2) = genl1 + 2); [|lia]. done. }
        iDestruct "H" as "(eGs & geGs & BIG)". iFrame "eGs geGs".
        iCombine "SI4e BIG" as "BIG". iEval (rewrite -big_sepL_sep) in "BIG".

        iDestruct (big_sepL_impl_res _
          (⎡ mono_list_auth_own γfen 1 Hfen4 ⎤ ∗ sbs.(SlotBag) γsb lBag sbvmap4 slist4)%I
          with "[$Hγfen●4 $Hγsb●4] BIG []") as "[Res BIG]"; [|iFrame "BIG Res"].
        iModIntro. iIntros (si slot slist4si) "[Hγfen●4 Hγsb●4] [SIinner Inner]".
        iDestruct "SIinner" as (???) "((%sbvmap4slot & %Nvs & %INCview & %INCepoch & %UBge4) & #SMI & _)".
        iDestruct "Inner" as (Vb) "[G@Vb #VbInv]".

        (* FIXME: complete duplicated proof as above *)
        iDestruct "VbInv" as "[-> | CASE]".
        { iDestruct (view_at_mono_2 _  V3 with "G@Vb") as "G"; [done|].
          iDestruct (view_at_elim with "⊒V3 G") as "G".
          iFrame "Hγfen●4 Hγsb●4 G". }

        iDestruct "CASE" as (vs') "[SeenSlot (%i & %Hi & %HSi)]".
        iDestruct (SlotBag_SeenSlot_obj' with "Hγsb●4 SeenSlot") as %H.
        destruct H as [_ (vs'' & sbvmap4slot' & PREvs'vs)].
        rewrite sbvmap4slot in sbvmap4slot'. inversion sbvmap4slot'. subst vs''. clear sbvmap4slot'.
        apply (fmap_prefix fst) in PREvs'vs as fstPREvs'vs.
        eapply prefix_lookup_Some in Hi as Hi'; [|done].
        eapply prefix_lookup_Some in HSi as HSi'; [|done].
        apply lookup_lt_Some in HSi' as LTSi.

        have [[x Vb'] Hi''] : is_Some (vs !! i).
        { rewrite lookup_lt_is_Some. lia. }
        rewrite list_lookup_fmap Hi'' in Hi'. inversion Hi'. subst x. clear Hi'. rename Hi'' into Hi'.

        iDestruct (big_sepL2_lookup _ _ _ i with "SMI") as "H".
        { rewrite lookup_take_Some. split; [done|]. lia. }
        { rewrite lookup_drop (_: 1 + i = S i); [|lia]. done. }
        iDestruct "H" as (????) "[[%EQ1 %EQ2] H]".
        inversion EQ1. subst v1 V0. clear EQ1.
        inversion EQ2. subst v2 V2. clear EQ2.
        iDestruct "H" as (fidx' hfen') "[IDXfidx' [%LEgenhfen' %Hfen'obs]]".

        set fidx := length Hfen2.
        iDestruct (mono_list_idx_own_get fidx with "Hγfen◯2") as "IDXfidx".
        { rewrite lookup_app_1_eq. done. }
        iDestruct (fence_is_lt with "IDXfidx' IDXfidx Hγfen●4 HFMono4") as %LTfidx'fidx; [lia|].
        iDestruct (fence_history_monotone with "IDXfidx' IDXfidx Hγfen●4 HFMono4") as %[_ COND]; [done|].

        destruct Hfen'obs as (vs'' & hfen'si & EQlenvs'').
        apply COND in hfen'si as H.
        destruct H as (vs''' & hfen2si & PREvs''vs''').

        iDestruct (big_sepM_lookup with "CASEb3") as "H"; [exact hfen2si|].
        iDestruct "H" as (vs'''' i' V') "[[%slot' SeenSlot'] (%LEi' & %vs''''i' & %LeV'V3 & %CASEi')]".
        iDestruct (SlotBag_SeenSlot_obj' with "Hγsb●4 SeenSlot'") as %[slist4si' H].
        rewrite slist4si in slist4si'. inversion slist4si'. subst slot'. clear slist4si'.
        destruct H as (vs0 & sbvmap4slot' & PREvs''''vs).
        rewrite sbvmap4slot in sbvmap4slot'. inversion sbvmap4slot'. subst vs0. clear sbvmap4slot'.

        apply (fmap_prefix fst) in PREvs''''vs as fstPREvs''''vs.
        apply (fmap_prefix snd) in PREvs''''vs as sndPREvs''''vs.
        eapply prefix_lookup_Some in vs''''i' as vs''''i'a; [|done].
        apply prefix_length in PREvs''vs''' as LElen1.
        have LEii' : i ≤ i' by lia.
        destruct (decide (i' = i)) as [->|NEQi'i].
        { destruct CASEi' as [CASE|CASE];
          (eapply prefix_lookup_Some in CASE; [|done]);
          rewrite list_lookup_fmap Hi' in CASE; inversion CASE. lia. }

        have LeVbV' : Vb ⊑ V'.
        { eapply (INCview (S i) i'); [|done|lia].
          rewrite list_lookup_fmap HSi'. done. }

        iDestruct (view_at_mono_2 _ V3 with "G@Vb") as "G@V3"; [solve_lat|].
        iDestruct (view_at_elim with "⊒V3 G@V3") as "G".
        iFrame "Hγfen●4 Hγsb●4 G". }

    iAssert ([∗ list] si ∈ seq 0 (length slist4),
      epoch_history_guard γeh (genl1 + 2) si ∗ epoch_history_guard γgeh (genl1 + 2) si)%I
      with "[BIGguard]" as "BIGguard".
    { iClear "#". clear. iInduction slist4 as [|slot slist4] "IH" using rev_ind.
      { simpl. done. }

      iDestruct (big_sepL_snoc with "BIGguard") as "[BIG H]".
      iDestruct ("IH" with "BIG") as "BIG".
      rewrite app_length /= (_: length slist4 + 1 = S (length slist4)); [|lia].
      rewrite seq_S Nat.add_0_l. iApply big_sepL_snoc. iFrame "BIG H". }

    iEval (rewrite !big_sepL_sep) in "BIGguard".
    iDestruct "BIGguard" as "[BIG1 BIG2]".

    have [LE1 LE2] : length ehist4 ≤ length ehist4' ∧ length gehist4 ≤ length gehist4'.
    { destruct (decide (ge4 = genl1 + 3)) as [EQ|NEQ]; destruct CASEEQ as [-> ->];
        [rewrite !app_length /=|]; lia. }

    iAssert (⌜ take (genl1 + 2) ehist4 = take (genl1 + 2) ehist4' ⌝)%I with "[-]" as %->.
    { iPureIntro. destruct (decide (ge4 = genl1 + 3)) as [EQ|NEQ];
        destruct CASEEQ as [-> ->]; [rewrite take_app_le; [|lia]|]; done. }

    iAssert (⌜ take (genl1 + 2) gehist4 = take (genl1 + 2) gehist4' ⌝)%I with "[-]" as %->.
    { iPureIntro. destruct (decide (ge4 = genl1 + 3)) as [EQ|NEQ];
        destruct CASEEQ as [-> ->]; [rewrite take_app_le; [|lia]|]; done. }

    iAssert (⌜ genl1 + 2 < length ehist4' - 2 ⌝)%I with "[-]" as %LTcond1.
    { iPureIntro. destruct (decide (ge4 = genl1 + 3)) as [EQ|NEQ];
        destruct CASEEQ as [-> ->]; [rewrite app_length /=|]; lia. }
    iDestruct (epoch_history_grow_finalized with "Hγeh●4 eGf eGs BIG1") as "#eGf'"; [done|].

    iAssert (⌜ genl1 + 2 < length gehist4' - 2 ⌝)%I with "[-]" as %LTcond2.
    { iPureIntro. destruct (decide (ge4 = genl1 + 3)) as [EQ|NEQ];
        destruct CASEEQ as [-> ->]; [rewrite app_length /=|]; lia. }
    iDestruct (epoch_history_grow_finalized with "Hγgeh●4 geGf geGs BIG2") as "#geGf'"; [done|].

    repeat iExists _. iFrame "eGf' geGf'". iPureIntro.
    rewrite !take_length !Nat.min_l; [|lia..]. lia. }

  iDestruct (view_at_intro_incl with "GETfinalized ⊒V3") as (V3') "(⊒V3' & %LeV3V3' & GETfinalized@V3')".

  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅
    with "[$Hγge●4 $d₂↦ $⊒Mγge1 $⊒V3']"); try done; [solve_ndisj|].
  iIntros (b4 el4 genl4 vl4 Vl4 V4 mol4' omog4' eVl4 eVln4)
    "(Pures & #UBl4 & #el4✓eVl4 & #eln4✓eVln4 & Hγge●4 & #⊒V4 & _ & d₂↦ & CASE)".
  iDestruct "Pures" as %(Eqgenl4 & eVl4EV & LeV3'V4).

  iDestruct "CASE" as "[(Pures & _) | [Pures Vw4]]".
  { (* CAS failed. Just finish the operation *)
    iDestruct "Pures" as %(-> & NEqvl4 & -> & Homog4 & eVln4EV & eVln4SYNC).

    iAssert (⌜ genl1 ≤ genl4 ⌝)%I with "[-]" as %LEgenl1genl4.
    { iDestruct (big_sepS_elem_of _ _ (length Eg1) with "UBl4") as "eln1≤el4"; [set_solver-|].
      iDestruct (OmoEq_Le_trans with "el1=eln1 eln1≤el4") as "el1≤el4".
      iDestruct (OmoAuth_OmoSnapOmo with "Hγge●4 Hγge◯1") as %PRE.
      rewrite -lookup_omo_wr_event in Eqgenl1.
      eapply lookup_omo_mono in Eqgenl1 as Eqgenl1'; [|done].
      iDestruct (OmoLe_Le _ _ _ _ _ _ _ (wr_event genl4) with "Hγge●4 el1≤el4") as %Le; [done|..].
      { rewrite lookup_omo_wr_event Homog4 omo_insert_r_write_op. done. }
      simpl in Le. iPureIntro. done. }

    destruct (decide (ge4 = genl1 + 3)) as [EQge4|NEQge4].
    { apply lookup_lt_Some in Eqgenl4 as LTgenl4. rewrite -omo_write_op_length in LTgenl4.
      have EQ : genl4 = genl1 by lia. subst genl4.
      iDestruct (big_sepL_lookup with "GEMI4") as "H"; [exact Eqgenl4|].
      iDestruct "H" as (????) "(EINFO & _ & _ & [%EV _])".
      iDestruct (OmoEinfo_agree with "el4✓eVl4 EINFO") as %<-. iClear "EINFO".
      rewrite eVl4EV in EV. inversion EV. subst vl4 Vm. clear EV.
      inversion NEqvl4. lia. }
    iDestruct ("GETfinalized" with "[] Hγeh●4 Hγgeh●4 Hγfen●4 Hγsb●4 SI4 GEI4")
      as (??) "(#eGf' & #geGf' & [%EQlenehistF' %EQlengehistF'])"; [done|].

    (* Close the invariant *)
    iMod ("Inv_close" with "[Hγinfo●4 Hγptrs●4 Hγeh●4 Hγgeh●4 Hγrs●4 Hγsb●4 Hγrl●4
      Hγav●4 Hγfen●4 GEI4 SI4 UF4 Hγge●4 d₂↦ d↦ d₁↦ API4 RecInfo4 BIG_rL4]") as "_".
    { repeat iExists _. iFrame "Hγinfo●4 Hγptrs●4 Hγeh●4 Hγgeh●4 Hγrs●4 Hγsb●4 Hγrl●4
        Hγav●4 Hγfen●4 ARE4 GEI4 SI4 UF4 Hγge●4 d₂↦ d↦ d₁↦ API4 RecInfo4 BIG_rL4".
      rewrite Homog4 omo_insert_r_write_op omo_insert_r_length.
      iFrame "HFR4 HFMono4 SRI@Vbrcu GEMI4". iPureIntro. split_and!; try done. }

    iModIntro. wp_pures. iApply "HΦ". iSplitR; [done|]. iFrame "eGf' geGf'".
    iPureIntro. lia. }

  (* CAS success *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "Vw4" as (Vw4 (Eqmol4 & Homog4 & eVln4EV & eVln4SYNC & LeVl4Vw4 &
    NEqVl4Vw4 & NLeV4Vl4 & NEqV3'V4 & LeV4Vw4)) "_".

  destruct (decide (ge4 = genl1 + 3)) as [EQge4SSSgenl1|NEQge4SSSgenl1]; last first.
  { iExFalso.
    iDestruct (big_sepL_lookup with "GEMI4") as "H"; [exact Eqgenl4|].
    iDestruct "H" as (????) "(EINFO & _ & _ & [%EV _])".
    iDestruct (OmoEinfo_agree with "el4✓eVl4 EINFO") as %<-. iClear "EINFO".
    rewrite eVl4EV in EV. inversion EV. lia. }

  (* Update resources *)
  set ehist4' := ehist4 ++ [∅].
  set gehist4' := gehist4 ++ [∅].
  set ge4' := length ehist4' - 1.
  have EQge4' : ge4' = ge4 + 1.
  { subst ge4' ehist4'. rewrite app_length /=. lia. }

  set reclaimable4 := gset_to_coPset (fold_hist (take (ge4 - 2) ehist4)).
  set reclaimable4' := gset_to_coPset (fold_hist (take (ge4 - 1) ehist4)).
  have Subrec4rec4' : reclaimable4 ⊆ reclaimable4'.
  { subst reclaimable4 reclaimable4'. apply gset_to_coPset_subset.
    have [x Hx] : is_Some (ehist4 !! (ge4 - 2)).
    { rewrite lookup_lt_is_Some. lia. }
    rewrite (_: ge4 - 1 = S (ge4 - 2)); [|lia].
    erewrite take_S_r; [|done]. rewrite fold_hist_snoc. set_solver-. }

  (* Take ⎡ toks ... ⎤ from the `SlotInfos` and re-establish the invariant *)
  iAssert (SlotInfos γV γtok γeh γe_nums γfen slist4 sbvmap4 ge4' ∗
    ⎡ toks γtok (reclaimable4' ∖ reclaimable4) ⊤ ⎤ ∗
    epoch_history_auth γeh ehist4)%I with "[SI4 Hγeh●4]" as "(SI4 & Toks & Hγeh●4)".
  { iDestruct "SI4" as (reclaimable4'') "(SI4a & SI4b & SI4c & SI4d & SI4e)".

    iAssert (⌜ reclaimable4'' = reclaimable4 ⌝)%I with "[-]" as %->.
    { iDestruct "SI4a" as (? ehistF') "[eGf' [%LElen ->]]".
      iDestruct (epoch_history_finalized_prefix_obj with "Hγeh●4 eGf'") as %PRE.
      rewrite gset_to_coPset_eq.
      iAssert (⌜ take (ge4 - 2) ehistF' = take (ge4 - 2) ehist4 ⌝)%I
        with "[-]" as %EQ; [|rewrite EQ; done]. iPureIntro.

      have PRE' : ehistF' `prefix_of` ehist4.
      { etransitivity; [exact PRE|]. apply prefix_take. }
      have PRE'' : (take (ge4 - 2) ehistF') `prefix_of` ehist4.
      { etransitivity; [|exact PRE']. apply prefix_take. }
      apply (prefix_weak_total _ (take (ge4 - 2) ehist4)) in PRE'' as CASE; [|apply prefix_take].

      destruct CASE as [PRE'''|PRE''']; [|symmetry];
      (eapply prefix_length_eq; [done|]); rewrite !take_length; lia. }

    iDestruct (toks_delete_1 _ _ _ (reclaimable4' ∖ reclaimable4) with "SI4d")
      as "[SI4d Tok_from]"; [set_solver-|].
    rewrite (_: ⊤ ∖ reclaimable4 ∖ (reclaimable4' ∖ reclaimable4) = ⊤ ∖ reclaimable4'); [|set_solver +Subrec4rec4'].

    iDestruct (big_sepL_impl_res _ (epoch_history_auth γeh ehist4)%I _
      (λ si slot, SlotInfosInner γV γtok γeh γe_nums γfen sbvmap4 ge4' reclaimable4' si slot ∗
          ⎡ toks γtok (reclaimable4' ∖ reclaimable4) {[sid si]} ⎤)%I
      with "Hγeh●4 SI4e []") as "[Hγeh●4 SI4e]".
    { iModIntro. iIntros (si slot slist4si) "Hγeh●4 Inner".
      iDestruct "Inner" as (???) "(Pures & SMI & si↦γV & si↦γV' & CASE_Aflag)".
      iFrame "SMI si↦γV si↦γV'".

      destruct Aflag.
      - iDestruct "CASE_Aflag" as (ehistF' fidx' hfen') "(eGf' & Toks & Hγe_nums● & Res)".
        iDestruct (mono_nats_auth_lb_valid with "Hγe_nums● Hγe_nums◯3") as %LElenehistF'; [set_solver-|].
        iFrame "Hγe_nums● Res".

        iAssert (⌜ gset_to_coPset (fold_hist ehistF') = reclaimable4' ⌝)%I with "[-]" as %EQrec4'.
        { subst reclaimable4'. rewrite gset_to_coPset_eq.
          iAssert (⌜ ehistF' = take (ge4 - 1) ehist4 ⌝)%I with "[-]" as %->; [|done].
          iDestruct (epoch_history_finalized_prefix_obj' with "Hγeh●4 eGf'") as %PRE.
          iPureIntro. rewrite (_: length ehist4 - 2 = ge4 - 1) in PRE; [|lia].
          eapply prefix_length_eq; [done|]. rewrite take_length. lia. }

        iDestruct (toks_delete_1 _ _ _ (reclaimable4' ∖ reclaimable4) with "Toks")
          as "[Toks Tok]"; [by rewrite EQrec4'|].
        rewrite EQrec4' difference_diag_L.
        iFrame. rewrite difference_diag_L. iFrame.

        iDestruct "Pures" as "(%H1 & %H2 & %H3 & %H4 & %UBge4)".
        iPureIntro. split_and!; try done.
        intros i e Hi. apply UBge4 in Hi. lia.
      - iDestruct "CASE_Aflag" as "[Toks Res]".

        iDestruct (toks_delete_1 _ _ _ (reclaimable4' ∖ reclaimable4) with "Toks")
          as "[Toks Tok]"; [set_solver-|].
        rewrite (_: ⊤ ∖ reclaimable4 ∖ (reclaimable4' ∖ reclaimable4) = ⊤ ∖ reclaimable4'); [|set_solver +Subrec4rec4'].
        iFrame. iSplitL "Pures".
        + iDestruct "Pures" as "(%H1 & %H2 & %H3 & %H4 & %UBge4)".
          iPureIntro. split_and!; try done.
          intros i e Hi. apply UBge4 in Hi. lia.
        + iDestruct "Res" as (ge') "(%CONDge' & Hγe_nums● & _)".
          iDestruct (mono_nats_auth_lb_valid with "Hγe_nums● Hγe_nums◯3") as %Le; [set_solver-|].
          have EQ : ge' = ge4 by lia. subst ge'.

          iExists ge4. iFrame. iSplitL; [iPureIntro; lia|].
          iRight. iRight. iPureIntro. lia. }

    iEval (rewrite big_sepL_sep) in "SI4e". iDestruct "SI4e" as "[SI4e BIGtok]".

    iAssert (⎡ toks γtok (reclaimable4' ∖ reclaimable4) ⊤ ⎤)%I with "[Tok_from BIGtok]" as "Tok".
    { iClear "#". clear. iInduction slist4 as [|slot slist4] "IH" using rev_ind.
      { simpl. rewrite sids_from_0. iFrame. }

      iDestruct (big_sepL_snoc with "BIGtok") as "[BIGtok Tok]".
      rewrite app_length /= (_: length slist4 + 1 = S (length slist4)); [|lia].
      iCombine "Tok_from Tok" as "Tok".
      rewrite toks_union_2; [|by apply sids_from_sid_disjoint; lia].
      rewrite -sids_from_S.
      iDestruct ("IH" with "Tok BIGtok") as "Tok". iFrame "Tok". }

    iFrame. iSplitL "SI4a".
    - iExists _,_. iFrame "eGf@Vl1". iPureIntro.
      rewrite EQge4' (_: ge4 + 1 - 2 = ge4 - 1); [|lia].
      rewrite take_length. split; [lia|].
      rewrite take_take Nat.min_l; [|lia]. done.
    - rewrite EQge4' Nat.add_sub.
      iEval (rewrite (_: genl1 + 3 = ge4); [|lia]) in "Hγe_nums◯3".
      iFrame "Hγe_nums◯3".

      iDestruct "SI4c" as (ge') "(%CONDge' & Hγe_nums● & CASE)".
      iDestruct (mono_nats_auth_lb_valid with "Hγe_nums● Hγe_nums◯3") as %Le.
      { specialize (sids_from_nonempty (length slist4)) as H. set_solver +H. }

      have EQ' : ge' = ge4 by lia. subst ge'.
      iDestruct "CASE" as "[_|%EQ]"; [|lia].
      iExists ge4. iSplitR; [iPureIntro; lia|]. iFrame. iRight. done. }

  iMod (epoch_history_advance with "Hγeh●4") as "[Hγeh●4 Guards]".
  iMod (epoch_history_advance with "Hγgeh●4") as "[Hγgeh●4 gGuards]".

  iAssert (@{V3'} ∃ ehistF gehistF,
      epoch_history_finalized γeh ehistF ∗ epoch_history_finalized γgeh gehistF ∗
      ⌜length ehistF = (genl1 + 3)%nat ∧ length gehistF = (genl1 + 3)%nat⌝)%I
    with "[-]" as (ehistF' gehistF') "(#eGf'@V3' & #geGf'@V3' & [%EQlenehistF' %EQlengehistF'])".
  { iCombine "Hγeh●4 Hγgeh●4 Hγfen●4 Hγsb●4 SI4 GEI4" as "Res".
    iDestruct (view_at_objective_iff _ V3' with "Res") as "Res".
    iCombine "Res GETfinalized@V3'" as "Res".
    iApply (view_at_mono with "Res"); [done|].
    iIntros "[(Hγeh●4 & Hγgeh●4 & Hγfen●4 & Hγsb●4 & SI4 & GEI4) GET]".
    iApply ("GET" with "[] Hγeh●4 Hγgeh●4 Hγfen●4 Hγsb●4 SI4 GEI4").
    iPureIntro. done. }

  (* Re-establish `GhostEpochInformations` invariant *)
  iAssert (|==> GhostEpochInformations sbs γsb γV γeh γgeh γe_nums lBag ge4' slist4 sbvmap4)%I
    with "[GEI4 Guards gGuards]" as ">GEI4".
  { iAssert (|==> epoch_history_guards γeh ge4' (length slist4) ∗
      epoch_history_guards γgeh ge4' (length slist4) ∗
      [∗ list] si↦slot ∈ slist4,
        @{∅} (epoch_history_guard γeh ge4' si ∗
              epoch_history_guard γgeh ge4' si))%I
      with "[Guards gGuards]" as ">(Guards & gGuards & BIGguard)".
    { iClear "#".
      rewrite (_: length ehist4 = ge4'); [|lia].
      rewrite (_: length gehist4 = ge4'); [|lia]. clear.

      iInduction slist4 as [|slot slist4] "IH" using rev_ind.
      { iModIntro. iFrame. iApply big_sepL_nil. done. }

      iMod ("IH" with "Guards gGuards") as "(Guards & gGuards & BIG)". iClear "IH".
      iMod (epoch_history_new_guard with "Guards") as "[Guards eG]".
      iMod (epoch_history_new_guard with "gGuards") as "[gGuards geG]".

      iModIntro. rewrite big_sepL_snoc app_length /=. iFrame. }

    iDestruct "GEI4" as "(GEI4a & GEI4b & GEI4c & GEI4d & GEI4e)".

    (* Re-establish `GE_minus_2_et_al` resource *)
    iAssert (|==> GE_minus_2_et_al sbs γsb γV γeh γgeh lBag ge4' slist4)%I with "[GEI4a GEI4b]" as ">GEI4a'".
    { iDestruct "GEI4a" as "(GEI4a₁ & GEI4a₂ & GEI4a₃)".
      iDestruct "GEI4b" as "(GEI4b₁ & GEI4b₂ & GEI4b₃ & GEI4b₄)".

      iAssert ([∗ list] si↦slot ∈ slist4,
        ⎡ (sid (ge4 - 1), sid si) ↦p2[γV]{ 1/2} false ⎤ ∗
        (∃ Vb, @{Vb} (epoch_history_guard γeh (ge4 - 1) si ∗
                      epoch_history_guard γgeh (ge4 - 1) si) ∗
                GuardViewInv sbs γsb lBag si slot Vb (ge4 - 1)))%I with "[GEI4b₄]" as "BIG".
      { iApply (big_sepL_impl with "GEI4b₄"). iModIntro.
        iIntros (si slot slist4si) "H".
        iDestruct "H" as (?) "[i↦γV CASE_Aflag]".

        destruct Aflag; [|iFrame].
        iExFalso. iDestruct "CASE_Aflag" as (?) "[_ Hγe_nums●]".
        iDestruct (mono_nats_auth_lb_valid with "Hγe_nums● Hγe_nums◯3") as %Le; [set_solver-|].
        lia. }

      iEval (rewrite big_sepL_sep) in "BIG". iDestruct "BIG" as "[BIG1 BIG2]".
      iAssert (|==> ⎡ ({[sid (ge4 - 1)]}, sids_to (length slist4)) ↦P2[γV]{ 1/2 } false ⎤)%I
        with "[BIG1]" as ">HγV".
      { iClear "#". clear. iInduction slist4 as [|slot slist4] "IH" using rev_ind.
        { simpl. rewrite sids_to_0. iMod ghost_vars2_get_empty_2 as "H". iModIntro. iFrame "H". }

        iDestruct (big_sepL_snoc with "BIG1") as "[BIG H]".
        iMod ("IH" with "BIG") as "HγV".
        iCombine "HγV H" as "HγV".
        rewrite ghost_vars2_union_2; [|by apply sids_to_sid_disjoint].
        rewrite /= -sids_to_S app_length /= (_ : S (length slist4) = length slist4 + 1); [|lia].
        iModIntro. iFrame "HγV". }

      iCombine "GEI4a₁ GEI4b₁" as "HγV1". iCombine "GEI4a₂ HγV" as "HγV2".
      do 2 (rewrite ghost_vars2_union_1; [|by apply sids_to_sid_disjoint]).
      rewrite -sids_to_S (_: S (ge4 - 1) = ge4' - 1); [|lia].

      iModIntro. iFrame "HγV1 HγV2". rewrite (_: ge4' - 1 = S (ge4 - 1)); [|lia].
      rewrite seq_S. iApply big_sepL_snoc. iFrame "GEI4a₃".
      rewrite Nat.add_0_l. iFrame. }

    iRename "GEI4c" into "GEI4b'".

    rewrite (_: sids_from (ge4 + 1) = sids_from (ge4' + 1) ∪ {[sid ge4']}); last first.
    { rewrite EQge4' (_: ge4 + 1 + 1 = S (ge4 + 1)); [|lia]. rewrite -sids_from_S. done. }
    iEval (rewrite -ghost_vars2_union_1; [|by apply sids_from_sid_disjoint; lia]) in "GEI4d GEI4e".
    iDestruct "GEI4d" as "[GEI4d' HγV]". iDestruct "GEI4e" as "[GEI4e' HγV']".

    (* Re-establish `GE_minus` resource *)
    iAssert (GE_minus sbs γsb γV γeh γgeh γe_nums lBag ge4' slist4 sbvmap4)%I
      with "[HγV HγV' Guards gGuards BIGguard]" as "GEI4c'".
    { iFrame.

      iAssert ([∗ list] si↦slot ∈ slist4, ⎡ (sid ge4', sid si) ↦p2[γV]{ 1/2 } false ⎤)%I
        with "[HγV]" as "BIGγV".
      { iClear "#". clear. iInduction slist4 as [|slot slist4] "IH" using rev_ind.
        { iApply big_sepL_nil. done. }

        rewrite app_length /= (_: length slist4 + 1 = S (length slist4)); [|lia].
        rewrite sids_to_S -ghost_vars2_union_2; [|by apply sids_to_sid_disjoint].
        iDestruct "HγV" as "[H1 H2]".
        iDestruct ("IH" with "H1") as "BIG".
        iApply big_sepL_snoc. iFrame "BIG H2". }

      iCombine "BIGguard BIGγV" as "BIG". iEval (rewrite -big_sepL_sep) in "BIG".
      iApply (big_sepL_impl with "BIG"). iModIntro.
      iIntros (si slot slist4si) "[G si↦γV]".
      repeat iExists _. iFrame "si↦γV G". iLeft. done. }

    iModIntro. iFrame. rewrite EQge4' Nat.add_sub. iFrame "GEI4b'". }

  (* Re-establish `UnlinkFlags` invariant *)
  iAssert (UnlinkFlags γU info4 ehist4')%I with "[UF4]" as "UF4".
  { rewrite /UnlinkFlags fold_hist_snoc union_empty_r_L. iFrame. }

  (* Re-establish `GlobalEpochMsgInv` invariant *)
  iAssert (GlobalEpochMsgInv sbs γsb γge γeh γgeh γfen lBag (omo_write_op omog4'))%I
    with "[-]" as "#GEMI4'".
  { rewrite Homog4 omo_append_w_write_op. iApply big_sepL_snoc. iFrame "GEMI4".
    iExists eVln4,Vw4,_,_. iFrame "eln4✓eVln4 eGf'@V3' geGf'@V3'". iSplitL.
    - rewrite -omo_write_op_length {1}(_: length omog4 = S (length omog4 - 1)); [|lia].
      iDestruct (mono_list_idx_own_get (length Hfen2) with "Hγfen◯2") as "IDX".
      { rewrite lookup_app_1_eq. done. }
      repeat iExists _. iFrame "IDX". iSplitL; [iPureIntro; lia|].
      iIntros (si vs hfen2si).
      iDestruct (big_sepM_lookup with "CASEb3") as "H"; [exact hfen2si|].
      iDestruct "H" as (vs' i V') "[SeenSlot (%LE & _ & _ & %CASE)]".
      repeat iExists _. iFrame "SeenSlot". iPureIntro. split; [exact LE|].
      rewrite (_: length omog4 + 2 = genl1 + 3); [|lia]. done.
    - iPureIntro. rewrite eVln4EV -omo_write_op_length.
      rewrite (_: length omog4 + 3 = genl1 + 4); [|lia].
      rewrite (_: length omog4 + 2 = genl1 + 3); [|lia]. done. }

  (* Re-establish `AlivePtrsInfo` invariant *)
  iAssert (AlivePtrsInfo N γtok γinfo γptrs γgeh γav ptrs4 ehist4' gehist4')%I with "[API4]" as "API4".
  { iApply (big_sepM_impl with "API4"). iModIntro.
    iIntros (l a Hl) "H".

    rewrite (_: fold_hist ehist4' = fold_hist ehist4); last first.
    { rewrite fold_hist_snoc. set_solver-. }
    iDestruct "H" as (?????) "(H1 & H2 & H3 & H4 & H5 & CASE)".
    repeat iExists _. iFrame "H1 H2 H3 H4 H5". iDestruct "CASE" as "[H|H]"; [by iLeft|]. iRight.
    iDestruct "H" as (e Ie Vb) "[$ (%H1 & %H2 & %H3 & %H4)]".
    iExists e,Ie. iPureIntro. split_and!; try done.
    { rewrite lookup_app_l; [done|]. apply lookup_lt_Some in H2. done. }
    apply lookup_lt_Some in H2 as LT.
    rewrite take_app fold_hist_app. set_solver +H4. }

  (* Re-establish `ReclaimInfo` invariant *)
  iAssert (ReclaimInfo γR γtok γeh info4 ge4')%I with "[RecInfo4 Toks]" as "RecInfo4".
  { iDestruct "RecInfo4" as (reclaimable4'' reclaimed4) "(H1 & H2 & H3 & H4 & H5)".

    iAssert (⌜ reclaimable4'' = reclaimable4 ⌝)%I with "[-]" as %->.
    { subst reclaimable4. iDestruct "H1" as (??) "[eGf'' [%LElenehistF ->]]".
      rewrite gset_to_coPset_eq.
      iAssert (⌜ take (ge4 - 2) ehistF = take (ge4 - 2) ehist4 ⌝)%I with "[-]" as %->; [|done].
      iDestruct (epoch_history_finalized_valid_obj_1 with "eGf'' eGf") as %CASE.
      rewrite (_: genl1 + 2 = ge4 - 1) in CASE; [|lia].

      have PRE : take (ge4 - 2) ehistF `prefix_of` take (ge4 - 2) ehist4.
      { destruct CASE as [PRE|PRE].
        - destruct PRE as [l Hl].
          apply (f_equal (take (ge4 - 2))) in Hl.
          rewrite take_take Nat.min_l in Hl; [|lia].
          rewrite take_app in Hl. eexists. done.
        - destruct PRE as [l Hl].
          apply (f_equal (take (ge4 - 2))) in Hl.
          rewrite take_app in Hl.
          rewrite take_take Nat.min_l in Hl; [|lia].
          rewrite take_length Nat.min_l in Hl; [|lia].
          rewrite (_: ge4 - 2 - (ge4 - 1) = 0) in Hl; [|lia].
          rewrite take_0 in Hl. clear -Hl.
          exists []. simplify_list_eq. done. }

      iPureIntro. apply prefix_length_eq; [done|].
      rewrite !take_length. lia. }

    iDestruct (token2_valid_1 with "H5 Toks") as %DISJ; [done|].
    iCombine "H5 Toks" as "Toks". rewrite toks_union_1; [|set_solver-].
    iExists reclaimable4',reclaimed4. iFrame. iSplitR.
    { repeat iExists _. iFrame "eGf@Vl1". iPureIntro.
      rewrite EQge4' (_: ge4 + 1 - 2 = ge4 - 1); [|lia].
      rewrite take_length. split; [lia|].
      rewrite take_take Nat.min_l; [|lia]. done. }
    iDestruct (token2_get_subset_1 with "Toks") as "[$ _]".

    rewrite elem_of_subseteq. intros x IN.
    destruct (decide (x ∈ reclaimable4)) as [IN'|NIN'];
      [set_solver +IN IN'|set_solver +IN NIN']. }

  (* Close the invariant *)
  iMod ("Inv_close" with "[Hγinfo●4 Hγptrs●4 Hγeh●4 Hγgeh●4 Hγrs●4 Hγsb●4 Hγrl●4
    Hγav●4 Hγfen●4 GEI4 SI4 UF4 Hγge●4 d₂↦ d↦ d₁↦ API4 RecInfo4 BIG_rL4]") as "_".
  { repeat iExists _. iSplitR; [done|]. iFrame "Hγinfo●4 Hγptrs●4 Hγeh●4 Hγgeh●4 Hγsb●4 Hγrl●4
      Hγav●4 Hγfen●4 ARE4 GEI4 SI4 UF4 Hγge●4 d₂↦ d↦ d₁↦ API4 RecInfo4 BIG_rL4".
    iFrame "HFR4 HFMono4 SRI@Vbrcu GEMI4'".
    rewrite (_: fold_hist (ehist4 ++ [∅]) = fold_hist ehist4); [|by rewrite fold_hist_snoc; set_solver-].
    iFrame "Hγrs●4". iPureIntro.
    rewrite !app_length Homog4 omo_append_w_length /=. split_and!; try done; try lia.
    intros e l NIN. apply COND_info4_ptrs4.
    rewrite (_: length ehist4 + 1 - 1 - 2 = S (length ehist4 - 3)) in NIN; [|lia].
    rewrite take_app_le in NIN; [|lia].
    rewrite (_: length ehist4 - 1 - 2 = length ehist4 - 3); [|lia].

    have [x H] : is_Some (ehist4 !! (length ehist4 - 3)).
    { rewrite lookup_lt_is_Some. lia. }
    erewrite take_S_r in NIN; [|done]. rewrite fold_hist_snoc in NIN. set_solver +NIN. }

  iModIntro. wp_pures. iApply "HΦ". iSplitR; [done|].
  iDestruct (view_at_elim with "⊒V3' eGf'@V3'") as "eGf'".
  iDestruct (view_at_elim with "⊒V3' geGf'@V3'") as "geGf'".
  iFrame "eGf' geGf'". iPureIntro. lia.
Qed.

Lemma rcu_domain_do_reclamation_spec :
  rcu_domain_do_reclamation_spec' N code.rcu_domain_do_reclamation (RcuDomain N sbs rls).
Proof.
  rewrite /rcu_domain_do_reclamation_spec'. intros.
  iIntros "#D". iIntros (Φ) "!> _ HΦ". wp_lam.

  (* Apply `try_advance_spec` and get the global epoch *)
  wp_apply (try_advance_spec with "D [//]").
  iIntros (e ehistF gehistF γsb γrl γtok γinfo γptrs γeh γgeh γrs γU γV
    γR γe_nums γfen γge γges γav lBag rList) "(%Hγd & #eGf & #geGf & [-> %EQlenehistFgehistF])".
  unfold encode_wrapper in Hγd.

  wp_pure _ credit:"£". wp_pures. rewrite -[Z.to_nat 1]/(1%nat).
  iDestruct "D" as (?) "[⊒Vbrcu Inv]".

  (* Inv access 1: take a fraction of the retired list field. The non-atomic
     read that uses it happens after the invariant is closed. *)
  iApply fupd_wp.
  Local Opaque RcuDomainInternal.
  iInv "Inv" as "H" "Inv_close".
  Local Transparent RcuDomainInternal.
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?????????????????? info1 ptrs1 sbvmap1 slist1 rL1 ehist1
    gehist1 MaV1 Hfen1 Eg1 omog1 mog1 Vbg1) "H".
  iDestruct "H" as "(%Hγd' & Hγinfo●1 & Hγptrs●1 & Hγeh●1 & H)".
  iDestruct "H" as "(Hγgeh●1 & %EQlengehist1 & Hγrs●1 & Hγav●1 & %EQdomMaV1 & #ARE1 & Hγsb●1 & H)".
  iDestruct "H" as "(Hγrl●1 & (Hγfen●1 & #HFMono1 & #HFR1) & GEI1 & SI1 & UF1 & %Subehist1info1 & H)".
  iDestruct "H" as "([%VALlenehist1 %EQlenomog1] & Hγge●1 & d₂↦ & #GEMI1 & d↦ & d₁↦ & #SRI@Vbrcu & H)".
  iDestruct "H" as "(API1 & RecInfo1 & BIG_rL1 & %COND_info1_ptrs1)".
  smr.helpers.encode.encode_agree Hγd.
  set R1 := fold_hist ehist1.
  set ge1 := length ehist1 - 1.

  iDestruct (view_at_elim with "⊒Vbrcu SRI@Vbrcu") as "SRI".
  iDestruct "SRI" as "(ISB & IRL & _)".

  iAssert (@{Vbrcu} (∃ q, (d >> 1) ↦{q} #rList) ∗ (∃ q, (d >> 1) ↦{q} #rList))%I
    with "[d₁↦]" as "[d₁↦ [%q1 d₁↦']]".
  { iDestruct "d₁↦" as (?) "[ptr ptr']".
    iDestruct (view_at_elim with "⊒Vbrcu ptr'") as "ptr'".
    iSplitL "ptr"; iExists _; iFrame. }

  (* Close the invariant *)
  iMod ("Inv_close" with "[Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
    Hγav●1 Hγfen●1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1]") as "_".
  { repeat iExists _. iFrame "Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
      Hγav●1 Hγfen●1 ARE1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1".
    iFrame "HFR1 HFMono1 SRI@Vbrcu GEMI1". iPureIntro. split_and!; try done. }

  iModIntro. wp_read. iClear "d₁↦'". clear q1.

  (* Inv access 2: execute `retired_list_pop_all` *)
  wp_let.
  awp_apply (rls.(retired_list_pop_all_spec) _ _ _ (rcu_rlistN N) with "IRL").
  Local Opaque RcuDomainInternal.
  iInv "Inv" as "H".
  Local Transparent RcuDomainInternal.
  iDestruct "H" as (?????????????????? info2 ptrs2 sbvmap2 slist2 rL2 ehist2
    gehist2 MaV2 Hfen2 Eg2 omog2 mog2 Vbg2) "H".
  iDestruct "H" as "(>%Hγd' & >Hγinfo●2 & >Hγptrs●2 & >Hγeh●2 & H)".
  iDestruct "H" as "(>Hγgeh●2 & >%EQlengehist2 & >Hγrs●2 & >Hγav●2 & >%EQdomMaV2 & #ARE2 & >Hγsb●2 & H)".
  iDestruct "H" as "(>Hγrl●2 & (>Hγfen●2 & >#HFMono2 & #HFR2) & >GEI2 & >SI2 & >UF2 & >%Subehist2info2 & H)".
  iDestruct "H" as "(>[%VALlenehist2 %EQlenomog2] & >Hγge●2 & >d₂↦ & >#GEMI2 & >d↦ & >d₁↦ & _ & H)".
  iDestruct "H" as "(API2 & >RecInfo2 & BIG_rL2 & >%COND_info2_ptrs2)".
  smr.helpers.encode.encode_agree Hγd.
  set R2 := fold_hist ehist2.
  set ge2 := length ehist2 - 1.

  iAaccIntro with "Hγrl●2".
  { iIntros "Hγrl●2". iModIntro. iFrame "HΦ".
    repeat iExists _. iFrame "Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
      Hγav●2 Hγfen●2 ARE2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2".
    iFrame "HFR2 HFMono2 SRI@Vbrcu GEMI2". iPureIntro. split_and!; try done. }

  iIntros (oloc2) "[Hγrl●2 RNodes2]".

  (* Close the invariant *)
  iModIntro. iSplitL "Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
    Hγav●2 Hγfen●2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2".
  { repeat iExists _. iFrame "Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
      Hγav●2 Hγfen●2 ARE2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2".
    iFrame "HFR2 HFMono2 SRI@Vbrcu GEMI2". simpl. iPureIntro. split_and!; try done. }

  iIntros "_". wp_let.

  (* Löb induction to handle the loop
     : We will iterate through the retired list we've just got
       and deallocate all retired nodes that we can *)
  iLöb as "IH" forall (rL2 oloc2) "BIG_rL2 RNodes2".

  (* Termination condition: `oloc2 = None`?
     - If oloc2 = None, then it means that there is no more node to inspect in the retired list.
     - Otherwise, we are going to inspect the node. *)
  destruct oloc2 as [n2|].
  { wp_pure _ credit:"£". wp_pure _ credit:"£'". wp_if.
    iDestruct (rls.(retired_nodes_cons) with "RNodes2") as "H".
    iDestruct "H" as (r2 rL2' next2 size2 epoch2) "(-> & RNode & RNodes2)".
    wp_apply (rls.(retired_node_ptr_spec) with "[$RNode]"). iIntros "RNode". wp_let.
    wp_apply (rls.(retired_node_epoch_spec) with "[$RNode]"). iIntros "RNode". wp_let.
    wp_apply (rls.(retired_node_next_spec) with "[$RNode]"). iIntros "RNode". wp_pures.

    destruct (le_lt_dec (epoch2 + 3) (length gehistF + 1)) as [LESSSepoch2SgehistF|LTSgehistFSSSepoch2].
    - (* Retirement of this node was very long ago. We retire this node *)
      rewrite bool_decide_false; [|lia].
      wp_bind (code_retired_list.retired_node_size _)%E. wp_apply wp_fupd.
      wp_apply (rls.(retired_node_size_spec) with "[$RNode]"). iIntros "RNode".

      (* Inv access 3: cancel the invariant to get resources to free the node *)
      Local Opaque RcuDomainInternal.
      iInv "Inv" as "H" "Inv_close".
      Local Transparent RcuDomainInternal.
      iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
      iDestruct "H" as (?????????????????? info3 ptrs3 sbvmap3 slist3 rL3 ehist3
        gehist3 MaV3 Hfen3 Eg3 omog3 mog3 Vbg3) "H".
      iDestruct "H" as "(%Hγd' & Hγinfo●3 & Hγptrs●3 & Hγeh●3 & H)".
      iDestruct "H" as "(Hγgeh●3 & %EQlengehist3 & Hγrs●3 & Hγav●3 & %EQdomMaV3 & #ARE3 & Hγsb●3 & H)".
      iDestruct "H" as "(Hγrl●3 & (Hγfen●3 & #HFMono3 & #HFR3) & GEI3 & SI3 & UF3 & %Subehist3info3 & H)".
      iDestruct "H" as "([%VALlenehist3 %EQlenomog3] & Hγge●3 & d₂↦ & #GEMI3 & d↦ & d₁↦ & _ & H)".
      iDestruct "H" as "(API3 & RecInfo3 & BIG_rL3 & %COND_info3_ptrs3)".
      smr.helpers.encode.encode_agree Hγd.
      set R3 := fold_hist ehist3.
      set ge3 := length ehist3 - 1.

      iDestruct "BIG_rL2" as "[H BIG_rL2]".
      iDestruct "H" as (a2 Ie2) "(Retired & #Ie◯2 & %a2Ie2)".
      iDestruct "Retired" as (γc_a2 Vi_a2) "(Tok & #a2↪γinfo & r2↪γptrs & a2↪γU & a2↪γR)".
      iDestruct (ghost_map_lookup with "Hγinfo●3 a2↪γinfo") as %info3a2.

      iDestruct (epoch_history_finalized_prefix with "Hγeh●3 eGf") as %PREehistFehist3.
      iDestruct (epoch_history_finalized_prefix with "Hγgeh●3 geGf") as %PREgehistFgehist3.
      apply prefix_length in PREehistFehist3 as LElenehistFehist3.
      rewrite take_length Nat.min_l in LElenehistFehist3; [|lia].
      rewrite (_: length ehist3 - 2 = ge3 - 1) in LElenehistFehist3; [|lia].

      (* Get full ownership of ⎡ toks ... ⎤ from `ReclaimInfo` *)
      iAssert (|==> ⎡ toks γtok {[a2]} ⊤ ⎤ ∗
          ReclaimInfo γR γtok γeh info3 ge3)%I with "[RecInfo3 a2↪γR]" as ">[Toks RecInfo3]".
      { iDestruct "RecInfo3" as (reclaimable3 reclaimed3) "(#CONDrec3 & HγRt & HγRf & HγR & Toks)".
        have a2INinfo3 : a2 ∈ dom info3 by rewrite elem_of_dom.
        destruct (decide (a2 ∈ reclaimed3)) as [a2INreclaimed3|a2NINreclaimed3].
        { iDestruct (ghost_vars_agree with "HγRt a2↪γR") as %H; [|done].
          have H : a2 ∈ gset_to_coPset reclaimed3.
          { rewrite elem_of_gset_to_coPset. done. }
          set_solver +H. }

        set reclaimed3' := reclaimed3 ∪ {[a2]}.
        rewrite (_: dom info3 ∖ reclaimed3 = (dom info3 ∖ reclaimed3') ∪ {[a2]}); last first.
        { clear -a2INinfo3 a2NINreclaimed3. unfold_leibniz. apply set_equiv. intros x. split;
            intros IN; destruct (decide (x = a2)); set_solver. }
        iEval (rewrite gset_to_coPset_union gset_to_coPset_singleton) in "HγRf".
        rewrite ghost_vars_insert; last first.
        { unfold not. intros IN. rewrite elem_of_gset_to_coPset in IN. set_solver +IN. }
        iDestruct "HγRf" as "[HγRf a2↪γR']". iCombine "a2↪γR a2↪γR'" as "a2↪γR".
        iMod (ghost_vars_update true with "a2↪γR") as "[a2↪γR a2↪γR']".

        iAssert (⌜ a2 ∈ reclaimable3 ⌝)%I with "[-]" as %a2INrec3.
        { iDestruct "CONDrec3" as (??) "[Fin [%LEehistF ->]]".
          iDestruct (epoch_history_finalized_snap_obj with "Fin Ie◯2") as %H; [lia|].
          destruct H as (Ie' & HIe' & SubIe2Ie').
          iPureIntro. rewrite elem_of_gset_to_coPset elem_of_fold_hist.
          exists epoch2,Ie'. split; [|set_solver +a2Ie2 SubIe2Ie'].
          rewrite lookup_take_Some. split; [done|]. lia. }

        iDestruct (toks_delete_1 _ _ _ {[a2]} with "Toks") as "[Toks Tok]".
        { have NIN : a2 ∉ gset_to_coPset reclaimed3; [|set_solver +a2INrec3 NIN].
          rewrite not_elem_of_gset_to_coPset. done. }

        iModIntro. iFrame "Tok". repeat iExists _. iFrame "CONDrec3 HγRf HγR".
        subst reclaimed3'. rewrite gset_to_coPset_union gset_to_coPset_singleton.
        rewrite ghost_vars_insert; last first.
        { rewrite not_elem_of_gset_to_coPset. done. } iFrame.
        rewrite difference_difference_l_L. iFrame. }

      iDestruct (coP_ghost_map_lookup with "Hγptrs●3 r2↪γptrs") as %ptrs3r2.
      iDestruct (big_sepM_delete with "API3") as "[H API3]"; [exact ptrs3r2|].
      iDestruct "H" as (??? E_a2 ev_init2) "(a2↪γinfo' & †r2 & Hγc_a2● & #BIG✓γgeh_E_a2 & #INITa2@Vi_a2 & CASE)".
      iDestruct (ghost_map_elem_agree with "a2↪γinfo a2↪γinfo'") as %EQ. iClear "a2↪γinfo'".
      inversion EQ. subst size_a γc_a Vi_a. clear EQ.

      iDestruct "CASE" as "[%a2NIN|SubE_a2]".
      { iDestruct (epoch_history_auth_snap with "Hγeh●3 Ie◯2") as %H.
        destruct H as (Ie & HIe & SubIe2Ie). exfalso. apply a2NIN.

        rewrite elem_of_fold_hist. do 2 eexists. split; [exact HIe|].
        set_solver +a2Ie2 SubIe2Ie. }
      iDestruct (epoch_history_event_unique with "Hγeh●3") as %UNIQehist3.

      (* Prove that the `may_advance` operation fully observed all accesses to this node.
         - E_a2: a set of access events to the physical resources of this node
         - fold_hist gehistF: a set of access events in the finalized epochs we observed during the `may_advance` operation *)
      iAssert (⌜ E_a2 ⊆ fold_hist gehistF ⌝)%I with "[-]" as %SubE_a2gehistF.
      { iDestruct "SubE_a2" as (e Ie Vb) "[_ (_ & %HIe & %a2Ie & %Sub)]".
        iDestruct (epoch_history_auth_snap with "Hγeh●3 Ie◯2") as %H.
        destruct H as (Ie' & HIe' & SubIe2Ie').
        have a2Ie' : a2 ∈ Ie' by set_solver +a2Ie2 SubIe2Ie'.
        specialize (UNIQehist3 _ _ _ _ _ HIe HIe' a2Ie a2Ie') as [-> <-].

        rewrite (_: length gehist3 - 2 = ge3 - 1) in PREgehistFgehist3; [|lia].
        iPureIntro. etransitivity; [exact Sub|]. apply fold_hist_prefix.

        destruct PREgehistFgehist3 as [l Hl].
        apply (f_equal (take (length gehistF))) in Hl.
        rewrite take_take Nat.min_l in Hl; [|lia].
        rewrite take_app_ge in Hl; [|lia].
        rewrite (_: length gehistF - length gehistF = 0) in Hl; [|lia].
        rewrite take_0 app_nil_r in Hl.
        rewrite -(take_drop (epoch2 + 2) (take (length gehistF) gehist3)) in Hl.
        rewrite take_take Nat.min_l in Hl; [|lia]. symmetry in Hl.
        eexists. exact Hl. }

      iAssert (⊒Vi_a2)%I with "[-]" as "#⊒Vi_a2".
      { iDestruct "SubE_a2" as (e Ie Vb) "[a2↪γav (%LeVi_a2Vb & %HIe & %a2Ie & %Sub)]".
        iAssert (epoch_event_info γeh a2 (⊒Vb)%I)%I with "[-]" as "#a2✓γeh".
        { iDestruct (ghost_map_lookup with "Hγav●3 a2↪γav") as %Mav3a2.
          iDestruct (big_sepM_lookup with "ARE3") as "[_ $]". done. }
        iDestruct (epoch_history_auth_snap with "Hγeh●3 Ie◯2") as %H.
        destruct H as (Ie' & HIe' & SubIe2Ie').
        have a2Ie' : a2 ∈ Ie' by set_solver +a2Ie2 SubIe2Ie'.
        specialize (UNIQehist3 _ _ _ _ _ HIe HIe' a2Ie a2Ie') as [-> <-].

        iDestruct (epoch_history_finalized_acc with "eGf a2✓γeh") as "H".
        { rewrite elem_of_fold_hist. exists epoch2,Ie. split; [|done].
          eapply prefix_lookup_inv; [..|exact PREehistFehist3].
          - rewrite lookup_take_Some. split; [done|]. lia.
          - rewrite lookup_lt_is_Some. lia. }

        iApply monPred_in_mono; [|iFrame "H"]. simpl. done. }

      iDestruct (view_at_elim with "⊒Vi_a2 INITa2@Vi_a2") as "INITa2".
      iDestruct "INITa2" as (ty2) "(-> & Ex_a2 & CI_a2 & ⊒ev_init2)".

      (* Return the full ownership of ⎡ toks ... ⎤ and get full ownership of another tokens *)
      iMod (exchange_cancel with "Ex_a2 Toks") as "[r2↪γptrs' Tok_rsid]"; [solve_ndisj|].
      iCombine "Tok Tok_rsid" as "Tok". iCombine "r2↪γptrs r2↪γptrs'" as "r2↪γptrs".
      rewrite -dvcinv_tok_fractional; [|set_solver-]. rewrite -coP_ghost_map_elem_fractional; [|set_solver-].
      rewrite -top_complement_singleton.

      iAssert (dvcinv_seen_acq γc_a2 ({[ev_init2]} ∪ E_a2))%I with "[]" as "#SeenAcq".
      { iDestruct "BIG✓γgeh_E_a2" as "-#BIG". iDestruct "geGf" as "-#geGf". iDestruct "⊒ev_init2" as "-#⊒ev_init2".
        iClear "#". clear -SubE_a2gehistF.
        iInduction E_a2 as [|ev E_a2] "IH" using set_ind_L.
        { rewrite union_empty_r_L. iFrame "⊒ev_init2". }

        rewrite big_sepS_union; [|set_solver]. rewrite big_sepS_singleton.
        iDestruct "BIG" as "[H BIG]".
        iDestruct ("IH" with "[] BIG geGf ⊒ev_init2") as "#Seen"; [iPureIntro; set_solver|].
        iDestruct (epoch_history_finalized_acc with "geGf H") as "Seen'"; [set_solver|].

        rewrite (_: {[ev_init2]} ∪ ({[ev]} ∪ E_a2) = {[ev]} ∪ ({[ev_init2]} ∪ E_a2)); [|set_solver-].
        iCombine "Seen' Seen" as "Seen'". rewrite -dvcinv_seen_acq_join. iFrame "Seen'". }

      (* Cancel the view-dependent cancellable invariant holding the physical resource *)
      iMod (dvcinv_cancel with "CI_a2 Tok Hγc_a2● SeenAcq") as "[Res _]"; [solve_ndisj|].
      (* Get points-to resource for this retired node *)
      iDestruct (epoch_history_auth_snap with "Hγeh●3 Ie◯2") as %COND_Ie2.
      iMod (lc_fupd_elim_later_vprop with "£' Res") as "Res".
      iMod (ty2.(ty_res_na) with "Res") as "H"; [solve_ndisj|].
      iDestruct "H" as (vl2) "[%EQlenvl2 r2↦]".

      (* Delete the mapping `r2 ↦ a2` that says the latest allocation ID of memory location `r2` is `a2` *)
      iMod (coP_ghost_map_delete with "Hγptrs●3 r2↪γptrs") as "Hγptrs●3".

      (* Close the invariant *)
      iMod ("Inv_close" with "[Hγinfo●3 Hγptrs●3 Hγeh●3 Hγgeh●3 Hγrs●3 Hγsb●3 Hγrl●3
        Hγav●3 Hγfen●3 GEI3 SI3 UF3 Hγge●3 d₂↦ d↦ d₁↦ API3 RecInfo3 BIG_rL3]") as "_".
      { repeat iExists _. iFrame "Hγinfo●3 Hγptrs●3 Hγeh●3 Hγgeh●3 Hγrs●3 Hγsb●3 Hγrl●3
          Hγav●3 Hγfen●3 ARE3 GEI3 SI3 UF3 Hγge●3 d₂↦ d↦ d₁↦ API3 RecInfo3 BIG_rL3".
        iFrame"HFR3 HFMono3 SRI@Vbrcu GEMI3". iPureIntro. split_and!; try done.

        intros a l aNIN COND.
        destruct (decide (a = a2)) as [->|NEQ].
        { exfalso. apply aNIN. rewrite (_: length ehist3 - 1 - 2 = ge3 - 2); [|lia].
          rewrite elem_of_fold_hist.
          destruct COND_Ie2 as (Ie & HIe & SubIe2Ie).
          exists epoch2,Ie. split; [|set_solver +a2Ie2 SubIe2Ie].
          rewrite lookup_take_Some. split; [|lia]. done. }

        eapply COND_info3_ptrs3 in aNIN as H; [|done].
        rewrite lookup_delete_Some. split; [|done].
        unfold not. intros. subst l. rewrite ptrs3r2 in H. inversion H. subst a. done. }

      iModIntro. wp_let.

      (* Deallocate the memory location `r2` *)
      wp_apply (new_delete.wp_delete with "[$r2↦ †r2]").
      { solve_ndisj. } { lia. } { iLeft. rewrite EQlenvl2. iFrame. }
      iIntros "_". wp_seq.

      (* Execute `retired_node_drop` for cleanup *)
      wp_apply (rls.(retired_node_drop_spec) with "[$RNode]").
      iIntros "_". wp_seq.

      (* Prove the loop invariant for the next iteration *)
      iApply ("IH" with "HΦ BIG_rL2 RNodes2").
    - (* We cannot retire this node yet. Put this into retired list again *)
      rewrite bool_decide_true; [|lia].

      (* Inv access 3: execute `retired_list_push` *)
      awp_apply (rls.(retired_list_push_spec) _ _ _ _ _ _ _ _ (rcu_rlistN N) with "RNode IRL").
      Local Opaque RcuDomainInternal.
      iInv "Inv" as "H".
      Local Transparent RcuDomainInternal.
      iDestruct "H" as (?????????????????? info3 ptrs3 sbvmap3 slist3 rL3 ehist3
        gehist3 MaV3 Hfen3 Eg3 omog3 mog3 Vbg3) "H".
      iDestruct "H" as "(>%Hγd' & >Hγinfo●3 & >Hγptrs●3 & >Hγeh●3 & H)".
      iDestruct "H" as "(>Hγgeh●3 & >%EQlengehist3 & >Hγrs●3 & >Hγav●3 & >%EQdomMaV3 & #ARE3 & >Hγsb●3 & H)".
      iDestruct "H" as "(>Hγrl●3 & (>Hγfen●3 & >#HFMono3 & #HFR3) & >GEI3 & >SI3 & >UF3 & >%Subehist3info3 & H)".
      iDestruct "H" as "(>[%VALlenehist3 %EQlenomog3] & >Hγge●3 & >d₂↦ & >#GEMI3 & >d↦ & >d₁↦ & _ & H)".
      iDestruct "H" as "(API3 & >RecInfo3 & BIG_rL3 & >%COND_info3_ptrs3)".
      smr.helpers.encode.encode_agree Hγd.
      set R3 := fold_hist ehist3.
      set ge3 := length ehist3 - 1.

      iAaccIntro with "Hγrl●3".
      { iIntros "Hγrl●3". iModIntro. iFrame "HΦ BIG_rL2 £ £' RNodes2".
        repeat iExists _. iFrame "Hγinfo●3 Hγptrs●3 Hγeh●3 Hγgeh●3 Hγrs●3 Hγsb●3 Hγrl●3
          Hγav●3 Hγfen●3 ARE3 GEI3 SI3 UF3 Hγge●3 d₂↦ d↦ d₁↦ API3 RecInfo3 BIG_rL3".
        iFrame "HFR3 HFMono3 SRI@Vbrcu GEMI3". iPureIntro. split_and!; try done. }

      iIntros "Hγrl●3". iDestruct "BIG_rL2" as "[H BIG_rL2]".

      (* Close the invariant *)
      iModIntro. iSplitL "Hγinfo●3 Hγptrs●3 Hγeh●3 Hγgeh●3 Hγrs●3 Hγsb●3 Hγrl●3
        Hγav●3 Hγfen●3 GEI3 SI3 UF3 Hγge●3 d₂↦ d↦ d₁↦ API3 RecInfo3 BIG_rL3 H".
      { repeat iExists _. iFrame "Hγinfo●3 Hγptrs●3 Hγeh●3 Hγgeh●3 Hγrs●3 Hγsb●3 Hγrl●3
          Hγav●3 Hγfen●3 ARE3 GEI3 SI3 UF3 Hγge●3 d₂↦ d↦ d₁↦ API3 RecInfo3". simpl. iFrame "H BIG_rL3".
        iFrame "HFR3 HFMono3 SRI@Vbrcu GEMI3". simpl. iPureIntro. split_and!; try done. }

      iIntros "_". wp_seq.

      (* Prove the loop invariant for the next iteration *)
      iApply ("IH" with "HΦ BIG_rL2 RNodes2"). }

  (* We finished iteration. Terminate *)
  wp_pures. iApply "HΦ". done.
Qed.

End rcu_do_reclamation.
