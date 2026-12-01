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

Section rcu_guard_new.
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

Lemma guard_new_spec :
  guard_new_spec' N code.rcu_guard_new (RcuDomain N sbs rls) (BaseInactive N sbs rls).
Proof.
  rewrite /guard_new_spec'. intros.
  iIntros "#D" (Φ) "!> _ HΦ".

  wp_lam. wp_pure _ credit:"£". rewrite -[Z.to_nat 0]/(0%nat).
  iPoseProof "D" as (?) "[⊒Vbrcu Inv]".

  (* Inv access 1: take a fraction of the slot bag field. The non-atomic read
     that uses it happens after the invariant is closed. *)
  iApply fupd_wp.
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

  iAssert (@{Vbrcu} (∃ q, (d >> 0) ↦{q} #lBag) ∗ (∃ q, (d >> 0) ↦{q} #lBag))%I with "[d↦]" as "[d↦ [%q d↦']]".
  { iDestruct "d↦" as (?) "[d↦ d↦']". iDestruct (view_at_elim with "⊒Vbrcu d↦'") as "d↦'".
    iSplitL "d↦"; iExists _; iFrame. }

  (* Close the invariant *)
  iMod ("Inv_close" with "[Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
    Hγav●1 Hγfen●1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1]") as "_".
  { repeat iExists _. iFrame "Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
      Hγav●1 Hγfen●1 ARE1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1".
    iFrame "HFR1 HFMono1 SRI@Vbrcu GEMI1". iPureIntro. split_and!; try done. }

  iModIntro. wp_read. iClear "d↦'". clear q. wp_let.
  iDestruct (view_at_elim with "⊒Vbrcu SRI@Vbrcu") as "SRI".
  iDestruct "SRI" as "[ISB _]".

  (* Inv access 2: call `slot_bag_acquire_slot` *)
  have DISJslotN : (rcu_slotN N) ## histN by solve_ndisj.
  awp_apply (sbs.(slot_bag_acquire_slot_spec) _ _ _ _ (rcu_slotN N) DISJslotN with "ISB ⊒Vbrcu").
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

  iAaccIntro with "Hγsb●2".
  { iIntros "Hγsb●2". iModIntro. iSplitR "HΦ"; [|iFrame].
    repeat iExists _. iFrame "Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
      Hγav●2 Hγfen●2 ARE2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2".
    iFrame "HFR2 HFMono2 SRI@Vbrcu GEMI2". iPureIntro. split_and!; try done. }

  iIntros (? slot si) "(Hγsb●2 & Slot & (-> & %sbvmap2slot & ->))".

  set sbvmap2' := <[slot:=[(None, Vbrcu)]]> sbvmap2.
  set slist2' := slist2 ++ [slot].
  set si := length slist2. (* The new guard will have index `si` *)

  (* Take ⎡ (⊤, {[sid si]}) ↦P2[γV]{ 1/2 } false ⎤ from `GhostEpochInformations` resource,
     which asserts that this new guard (`si`th) has not been activated at any epoch. *)
  iAssert (|==> GhostEpochInformations sbs γsb γV γeh γgeh γe_nums lBag ge2 slist2' sbvmap2' ∗
      ⎡ (⊤, {[sid si]}) ↦P2[γV]{ 1/2 } false ⎤)%I with "[GEI2]" as ">[GEI2 [si↦γV si↦γV']]".
  { iDestruct "GEI2" as "(GEI2a & GEI2b & GEI2c & GEI2d & GEI2e)".

    (* First, get ⎡ (sids_to (ge2-1), {[sid si]}) ↦P2[γV]{ 1/2 } false ⎤ from `GE_minus_2_et_al` *)
    iAssert (|==> GE_minus_2_et_al sbs γsb γV γeh γgeh lBag ge2 slist2' ∗
        ⎡ (sids_to (ge2-1), {[sid si]}) ↦P2[γV]{ 1/2 } false ⎤)%I with "[GEI2a]" as ">[$ HγV]".
    { iDestruct "GEI2a" as "(GEI2a₁ & GEI2a₂ & GEI2a₃)".

      iEval (rewrite sids_from_S ghost_vars2_insert_2; [|by apply sids_from_not_elem_of; lia]) in "GEI2a₁".
      iDestruct "GEI2a₁" as "[GEI2a₁ [HγV $]]".
      rewrite (_: S (length slist2) = length slist2'); [|by rewrite app_length /=; lia].
      iCombine "GEI2a₂ HγV" as "GEI2a₂".
      rewrite -ghost_vars2_insert_2; [|by apply sids_to_not_elem_of; lia].
      rewrite -sids_to_S (_: S (length slist2) = length slist2'); [|by rewrite app_length /=; lia].
      iFrame "GEI2a₁ GEI2a₂". rewrite -big_sepL_bupd.
      iApply (big_sepL_impl with "GEI2a₃"). iModIntro.
      iIntros (i e Hi) "H".
      iDestruct "H" as "(eGs & geGs & BIG)".

      iMod (epoch_history_new_guard with "eGs") as "[eGs eG]".
      iMod (epoch_history_new_guard with "geGs") as "[geGs geG]".
      rewrite app_length /=. iFrame. iModIntro. iApply big_sepL_singleton.
      iExists ∅. rewrite Nat.add_0_r. iFrame. iLeft. done. }

    (* Second, get ⎡ (ge2-1, {[sid si]}) ↦P2[γV]{ 1/2 } false ⎤ and
       ⎡ (ge2, {[sid si]}) ↦P2[γV]{ 1/2 } false ⎤ from `GE_minus_2_et_al` *)
    iAssert (□ (∀ ge, GE_minus sbs γsb γV γeh γgeh γe_nums lBag ge slist2 sbvmap2 ==∗
        GE_minus sbs γsb γV γeh γgeh γe_nums lBag ge slist2' sbvmap2' ∗
        ⎡ (sid ge, sid si) ↦p2[γV]{ 1/2 } false ⎤))%I with "[]" as "#UPD".
    { iModIntro. iIntros (ge) "GEM". rewrite /GE_minus app_length /=.
      iDestruct "GEM" as "(HγV & eGs & geGs & BIG)".
      iEval (rewrite sids_from_S ghost_vars2_insert_2; [|by apply sids_from_not_elem_of;lia]) in "HγV".
      rewrite (_: S (length slist2) = length slist2 + 1); [|lia].
      iDestruct "HγV" as "[$ [HγV $]]".

      iMod (epoch_history_new_guard with "eGs") as "[eGs eG]".
      iMod (epoch_history_new_guard with "geGs") as "[geGs geG]".

      rewrite big_sepL_snoc. iFrame. iModIntro. iSplitL "BIG"; [|iFrame; by iLeft].
      iApply (big_sepL_impl with "BIG"). iModIntro.
      iIntros (si' slot' slist2si') "H".
      iDestruct "H" as (?) "[$ CASE_Aflag]".

      destruct Aflag; [|iFrame].
      iDestruct "CASE_Aflag" as (vs) "[[%Hvs %LASTvs] $]". iExists vs. iPureIntro. split; [|done].
      rewrite lookup_insert_ne; [done|]. unfold not. intros. subst slot'.
      rewrite sbvmap2slot in Hvs. done. }
    iMod ("UPD" with "GEI2b") as "[$ HγV']".
    iMod ("UPD" with "GEI2c") as "[$ HγV'']".

    (* Finally, get ⎡ (sids_from (ge2+1), {[sid si]}) ↦P2[γV]{ 1/2 } false ⎤ *)
    iEval (rewrite (sids_from_S (length slist2))) in "GEI2e".
    iEval (rewrite ghost_vars2_insert_2; [|by apply sids_from_not_elem_of; lia]) in "GEI2e".
    iDestruct "GEI2e" as "[GEI2e [HγV''' HγV'''']]".
    rewrite (_: S (length slist2) = length slist2'); [|by rewrite app_length /=; lia].
    iCombine "GEI2d HγV''''" as "GEI2d".
    rewrite -ghost_vars2_insert_2; [|by apply sids_to_not_elem_of; lia].
    rewrite -sids_to_S (_: S (length slist2) = length slist2'); [|by rewrite app_length /=; lia].

    iFrame. iModIntro.

    (* By combining these three, we can get ⎡ (⊤, {[sid si]}) ↦P2[γV]{ 1/2 } false ⎤ *)
    iCombine "HγV HγV'" as "HγV".
    rewrite -ghost_vars2_insert_1; [|by apply sids_to_not_elem_of; lia].
    rewrite -sids_to_S (_: S (ge2 - 1) = ge2); [|lia].
    iCombine "HγV HγV''" as "HγV".
    rewrite -ghost_vars2_insert_1; [|by apply sids_to_not_elem_of; lia].
    rewrite -sids_to_S (_: S ge2 = ge2 + 1); [|lia].
    iCombine "HγV HγV'''" as "HγV".
    rewrite ghost_vars2_union_1; [|set_solver-]. rewrite sids_to_sids_from_union. iFrame. }

  (* Re-establish `SlotInfos` invariant before closing the invariant *)
  iAssert (|={_}=> SlotInfos γV γtok γeh γe_nums γfen slist2' sbvmap2' ge2 ∗
      sbs.(SlotBag) γsb lBag sbvmap2' slist2' ∗ ⎡ mono_list_auth_own γfen 1 Hfen2 ⎤)%I
    with "[SI2 Hγsb●2 Hγfen●2 si↦γV']" as ">(SI2 & Hγsb●2 & Hγfen●2)".
  { iDestruct "SI2" as (reclaimable2) "($ & $ & SI2c & SI2d & SI2e)".
    iDestruct "SI2c" as (ge') "(%CONDge' & Hγe_nums● & #CASEge')".
    iEval (rewrite sids_from_S) in "Hγe_nums●".
    rewrite mono_nats_auth_union; [|by apply sids_from_sid_disjoint; lia].
    rewrite (_: S (length slist2) = length slist2'); [|by rewrite app_length /=; lia].
    iDestruct "Hγe_nums●" as "[$ Hγe_nums●]". iFrame "CASEge'".

    iEval (rewrite sids_from_S) in "SI2d".
    rewrite -toks_union_2; [|by apply sids_from_sid_disjoint; lia].
    rewrite (_: S (length slist2) = length slist2'); [|by rewrite app_length /=; lia].
    iDestruct "SI2d" as "[$ Tok]".

    destruct (decide (ge' = ge2)) as [->|NEQge'ge2].
    - iDestruct "CASEge'" as "[(%fidx & %hfen & IDXfidx & %EQgenhfen)|%EQ]"; [|lia].
      (* Temporarily put `SlotBag` (objective) under <sc> modality *)
      iMod (sc_objectively_intro (sbs.(SlotBag) γsb lBag sbvmap2' slist2') with "[Hγsb●2]") as "Hγsb●2".
      { iApply objective_objectively. iFrame. }
      iDestruct (mono_list_auth_idx_lookup with "Hγfen●2 IDXfidx") as %Hfenfidx.
      iDestruct (big_sepL_lookup with "HFR2") as "[_ >HFO@sc]"; [exact Hfenfidx|].

      iAssert (⌜ ∀ vs', hfen.(slot_obs) !! si = Some vs' → length vs' ≤ 1 ⌝)%I with "[-]" as %CONDhfensi.
      { iIntros (vs Hvs). iCombine "Hγsb●2 HFO@sc" as "RES".
        iApply sc_pure_elim. iApply sc_mono; [|iFrame "RES"].
        iIntros "[Hγsb●2 [_ BIG]]".
        iDestruct (big_sepM_lookup with "BIG") as "H"; [exact Hvs|].
        iDestruct "H" as (?) "SeenSlot".
        iDestruct (sbs.(SlotBag_SeenSlot) with "Hγsb●2 SeenSlot") as %[H1 H2].
        rewrite lookup_app_1_eq in H1. inversion H1. subst slot0. clear H1.
        destruct H2 as (vs' & Hvs' & PRE).
        rewrite lookup_insert in Hvs'. inversion Hvs'. subst vs'.
        apply prefix_length in PRE. simpl in PRE. iPureIntro. done. }

      (* Remove <sc> modality of `SlotBag` resource *)
      iEval (rewrite (objective_objectively (sbs.(SlotBag) γsb lBag sbvmap2' slist2')%I)) in "Hγsb●2".
      iEval (rewrite sc_objectively_elim monPred_objectively_elim) in "Hγsb●2". iFrame "Hγsb●2 Hγfen●2".

      iModIntro. iSplitR; [iPureIntro; lia|]. iApply big_sepL_snoc. iSplitL "SI2e".
      + iApply (big_sepL_impl with "SI2e"). iModIntro.
        iIntros (si' slot' slist2si') "H".
        iDestruct "H" as (???) "[Pures H]". iFrame "H".
        iDestruct "Pures" as "[%Hvs %H]". iPureIntro. split; [|done].
        rewrite lookup_insert_ne; [done|]. unfold not. intros. subst slot'.
        rewrite sbvmap2slot in Hvs. done.
      + iDestruct (ghost_vars2_delete_1 _ (sid si) with "si↦γV'") as "[H H']"; [set_solver-|].
        iExists [(None,Vbrcu)],(sid si),false. iFrame. iSplitL; last iSplitL; last iSplitL.
        * iPureIntro. rewrite lookup_insert. split_and!; try done.
          -- intros i j Vi Vj Hi Hj LEij. destruct i, j; try done.
             inversion Hi. inversion Hj. subst Vi Vj. done.
          -- intros i j ei ej Hi Hj LEij. destruct i, j; try done.
          -- intros i e Hi. destruct i; try done.
        * rewrite /SlotMsgInv /=. done.
        * done.
        * destruct (decide (hfen.(ge_no) = ge2)) as [EQ|NEQ].
          -- iRight. iLeft. iExists _,_. iFrame "IDXfidx". iPureIntro. split; [done|].
             intros vs' Hvs'. apply CONDhfensi in Hvs' as LElen.
             exists 0. split; [lia|]. left. done.
          -- iRight. iRight. iPureIntro. lia.
    - have EQ : ge' = ge2 - 1 by lia. subst ge'. iModIntro. iFrame "Hγsb●2 Hγfen●2".
      iSplitR; [iPureIntro; lia|]. iApply big_sepL_snoc. iSplitL "SI2e".
      + iApply (big_sepL_impl with "SI2e"). iModIntro.
        iIntros (si' slot' slist2si') "H".
        iDestruct "H" as (???) "[Pures H]". iFrame "H".
        iDestruct "Pures" as "[%Hvs %H]". iPureIntro. split; [|done].
        rewrite lookup_insert_ne; [done|]. unfold not. intros. subst slot'.
        rewrite sbvmap2slot in Hvs. done.
      + iDestruct (ghost_vars2_delete_1 _ (sid si) with "si↦γV'") as "[H H']"; [set_solver-|].
        iExists [(None,Vbrcu)],(sid si),false. iFrame. iSplitL; last iSplitL; last iSplitL.
        * iPureIntro. rewrite lookup_insert. split_and!; try done.
          -- intros i j Vi Vj Hi Hj LEij. destruct i, j; try done.
             inversion Hi. inversion Hj. subst Vi Vj. done.
          -- intros i j ei ej Hi Hj LEij. destruct i, j; try done.
          -- intros i e Hi. destruct i; try done.
        * rewrite /SlotMsgInv /=. done.
        * done.
        * iRight. iRight. done. }

  (* Prepare some basic stuffs to create `BaseInactive` *)
  iDestruct (OmoSnapOmo_get with "Hγge●2") as "#Hγge◯2".
  iDestruct (view_at_elim with "⊒Vbrcu SRI@Vbrcu") as "SRI".
  iDestruct "SRI" as "(_ & _ & ⊒Mγge)".
  iDestruct (OmoAuth_Linearizable with "Hγge●2") as %OMO_GOOD2.
  iDestruct (OmoAuth_omo_nonempty with "Hγge●2") as %Nomog2.

  (* Close the invariant *)
  iModIntro. iSplitL "Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
    Hγav●2 Hγfen●2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2".
  { repeat iExists _. iFrame "Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
      Hγav●2 Hγfen●2 ARE2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2".
    iFrame "HFR2 HFMono2 SRI@Vbrcu GEMI2". iPureIntro. split_and!; try done. }

  iIntros "_". wp_let.

  (* Allocate and initialize guard's internal fields *)
  wp_apply new_delete.wp_new; [done|lia|done|].
  iIntros (g) "([†g|%] & g↦ & _)"; [|lia].
  rewrite own_loc_na_vec_cons own_loc_na_vec_singleton. iDestruct "g↦" as "[g↦ g₁↦]".
  wp_pures. rewrite shift_0. wp_write. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.

  (* Construct the `BaseInactive` resource and finish the proof *)
  iApply "HΦ". repeat iExists _. iSplitR; [done|]. rewrite shift_0.
  iFrame. iFrame "D". iSplitR; [done|]. iSplitL.
  - have [geidx Hgeidx] : ∃ geidx, lookup_omo omog2 geidx = Some 0.
    { destruct (decide (Eg2 = [])) as [->|NEg2].
      { destruct omog2 as [|x]; [done|]. destruct x as [e es].
        have H1 : lookup_omo ((e, es) :: omog2) (wr_event 0) = Some e by done.
        eapply lookup_omo_event_valid in H1; [|done].
        rewrite lookup_lt_is_Some /= in H1. lia. }

      eapply lookup_omo_surjective; [done|]. rewrite lookup_lt_is_Some.
      destruct Eg2; try done; simpl; lia. }

    repeat iExists _. iFrame "⊒Mγge Hγge◯2". iPureIntro. split; [done|].
    simpl. apply Forall_singleton. done.
  - iExists Vbrcu. iFrame "⊒Vbrcu". done.
Qed.

End rcu_guard_new.
