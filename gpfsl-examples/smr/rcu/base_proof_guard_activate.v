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

Section rcu_guard_activate.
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

Lemma guard_activate_spec :
  guard_activate_spec' N code.rcu_guard_activate (BaseInactive N sbs rls) (BaseGuard N sbs rls).
Proof.
  rewrite /guard_activate_spec'. intros. iIntros "G HΦ".
  Local Opaque BaseInactive.
  iDestruct (view_at_intro with "G") as (V0) "[#⊒V0 G]".
  Local Transparent BaseInactive.
  iDestruct "G" as (??????????????????? g_slot g_si g_vs) "H".
  iDestruct "H" as "(%Hγd & #D@V0 & g↦ & g₁↦ & †g & Slot@V0 & %LASTg_vs & #⊒g_vs@V0 & #⊒g_vs_last@V0 & g_si↦γV)".
  iEval (rewrite view_at_objective_iff) in "†g g_si↦γV".
  iDestruct (view_at_elim with "⊒V0 g↦") as "g↦".
  iDestruct (view_at_elim with "⊒V0 g₁↦") as "g₁↦".
  iDestruct (view_at_elim with "⊒V0 Slot@V0") as "Slot".
  iDestruct (view_at_elim with "⊒V0 D@V0") as "D". iClear "D@V0".
  iDestruct "D" as (?) "[⊒Vbrcu Inv]".

  wp_pure _ credit:"£". wp_pures. rewrite !shift_0. wp_read.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_pures.
  rewrite -[Z.to_nat 2]/(2%nat). wp_bind (!ʳˡˣ _)%E.

  (* Inv access 1: read global epoch *)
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

  iDestruct (view_at_elim with "⊒V0 ⊒g_vs@V0") as "⊒g_vs".
  iDestruct "⊒g_vs" as (omog0 gev0 geidx0) "(Hγge◯0 & ⊒gev0 & [%Hgeidx0 %CONDgeidx0])".

  iAssert (⌜ lookup_omo omog1 geidx0 = Some gev0 ⌝)%I with "[-]" as %Hgeidx0'.
  { iDestruct (OmoAuth_OmoSnapOmo with "Hγge●1 Hγge◯0") as %PRE.
    iPureIntro. eapply lookup_omo_mono; done. }
  clear Hgeidx0. rename Hgeidx0' into Hgeidx0. iClear "Hγge◯0". clear omog0.

  iDestruct (OmoSnapOmo_get with "Hγge●1") as "#Hγge◯1".
  wp_apply (append_only_loc_relaxed_read with "[$Hγge●1 $d₂↦ $⊒gev0 $⊒V0]"); [solve_ndisj|].
  iIntros (el1 genl1 vl1 Vl1 V1 eVl1 eVln1)
    "(Pures & Hγge●1 & _ & #UBl1 & #el1✓eVl1 & #eln1✓eVln1 & #el1=eln1 & #⊒V1 & #▽⊒Vl1 & #⊒Mγge1@V1 & d₂↦)".
  iDestruct "Pures" as %(Eqgenl1 & eVl1EV & LeV0V1 & eVln1EV & eVln1SYNC).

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

  iModIntro. wp_let.
  iClear "eln1✓eVln1 GEMI1 ⊒g_vs@V0". clear eVln1EV eVln1SYNC EQlenomog1 LASTg_vs.
  iDestruct (view_at_mono_2 _ V1 with "⊒g_vs_last@V0") as "⊒g_vs_last@V1"; [done|]. iClear "⊒g_vs_last@V0".
  move: (length Eg1) => eln1.
  iDestruct (OmoEview_mono_obj _ _ {[eln1]} with "⊒Mγge1@V1") as "⊒Mγge1'@V1"; [set_solver-..|].
  iClear "⊒Mγge1@V1". iRename "⊒Mγge1'@V1" into "⊒Mγge1@V1".

  (* Prove the execution of `activate_loop` using the Löb induction *)
  iLöb as "IH" forall (el1 eln1 genl1 eVl1 Vl1 V1 gev0 geidx0 omog1 g_vs Hgeidx0 CONDgeidx0 Eqgenl1 eVl1EV LeV0V1)
    "Hγge◯1 el1✓eVl1 ⊒V1 ▽⊒Vl1 ⊒g_vs_last@V1 UBl1 ⊒gev0 el1=eln1 ⊒Mγge1@V1".

  (* Inv access 2: call `slot_set` *)
  wp_pure _ credit:"£".
  have DISJslotN : (rcu_slotN N) ## histN by solve_ndisj.
  awp_apply (sbs.(slot_set_spec) _ lBag _ _ _ _ (Some (genl1 + 3)) _ (rcu_slotN N) DISJslotN with "Slot ⊒V1").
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
  { iIntros "Hγsb●2". iModIntro. iSplitR "HΦ †g g_si↦γV g↦ g₁↦ £"; [|iFrame].
    repeat iExists _. iFrame "Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
      Hγav●2 Hγfen●2 ARE2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2".
    iFrame "HFR2 HFMono2 SRI@Vbrcu GEMI2". iPureIntro. split_and!; try done. }

  iIntros "([%slist2g_si %sbvmap2g_slot] & Hγsb●2 & Slot)".
  set sbvmap2' := <[g_slot:=g_vs ++ [(Some (genl1 + 3), V1)]]> sbvmap2.
  iDestruct (sbs.(SlotBag_NoDup) with "Hγsb●2") as %NDslist2.

  (* Prove that the global epoch (`genl1 + 3`) we've read at the beginning is not earlier than
     the the epochs (`e`) at which this guard was previously activated *)
  iAssert (⌜ ∀ i e, g_vs.*1 !! i = Some (Some e) → e ≤ genl1 + 3 ⌝)%I with "[-]" as %UBSSSgenl1.
  { iIntros (i e Hi). rewrite Forall_lookup in CONDgeidx0.
    apply CONDgeidx0 in Hi as LEe.
    iDestruct (OmoAuth_OmoSnapOmo with "Hγge●2 Hγge◯1") as %PRE.
    eapply lookup_omo_mono in Hgeidx0 as Hgeidx0'; [|done].
    apply lookup_omo_lt_Some in Hgeidx0' as LT.
    rewrite -lookup_omo_wr_event in Eqgenl1.
    eapply lookup_omo_mono in Eqgenl1 as Eqgenl1'; [|done].
    iDestruct (big_sepS_elem_of _ _ gev0 with "UBl1") as "gev0≤el1"; [set_solver-|].
    iDestruct (OmoLe_Le with "Hγge●2 gev0≤el1") as %Le; [done..|]. simpl in Le.
    iPureIntro. lia. }

  (* Prove that the global epoch (`genl1 + 3`) we've read at the beginning of the operation
     does not exceed current latest global epoch `ge2` *)
  iAssert (⌜ genl1 + 3 ≤ ge2 ⌝)%I with "[-]" as %LeSSSgenl1ge2.
  { iDestruct (OmoAuth_OmoSnapOmo with "Hγge●2 Hγge◯1") as %[_ PRE].
    apply prefix_length in PRE as LE.
    apply lookup_lt_Some in Eqgenl1 as LT.
    rewrite -!omo_write_op_length in LE LT. iPureIntro. lia. }

  (* Re-establish the `SlotInfos` invariant before closing the main invariant *)
  iAssert (SlotInfos γV γtok γeh γe_nums γfen slist2 sbvmap2' ge2 ∗
    ⎡ (⊤, {[sid g_si]}) ↦P2[γV]{1 / 2 / 2} false ⎤)%I
    with "[SI2 g_si↦γV]" as "[SI2 g_si↦γV]".
  { iDestruct "SI2" as (reclaimable2) "(CONDreclaimable2 & #≥pge2 & Hγe_num● & Toks & BIG)".
    iFrame "CONDreclaimable2 ≥pge2 Hγe_num● Toks".

    iDestruct (into_big_sepL slist2 g_si with "g_si↦γV") as "[_ BIG']".
    iCombine "BIG BIG'" as "BIG". rewrite -big_sepL_sep.
    iAssert ([∗ list] si↦slot ∈ slist2,
      SlotInfosInner γV γtok γeh γe_nums γfen sbvmap2' ge2 reclaimable2 si slot ∗
      if decide (si = g_si) then ⎡ (⊤, {[sid g_si]}) ↦P2[γV]{1 / 2 / 2} false ⎤ else emp)%I
      with "[BIG]" as "BIG".
    { iApply (big_sepL_impl with "BIG"). iModIntro. iIntros (si slot slist2si) "[Inner g_si↦γV]".
      destruct (decide (si = g_si)) as [->|NEQsi].
      - rewrite slist2g_si in slist2si. inversion slist2si. subst slot. clear slist2si.
        iDestruct "Inner" as (???) "((%sbvmap2g_slot' & %Ng_vs & %INCview & %INCepoch & %Lege2) &
          SMI & g_si↦γV' & g_si↦γV'' & CASE_Aflag)".
        rewrite sbvmap2g_slot in sbvmap2g_slot'. inversion sbvmap2g_slot'. subst vs. clear sbvmap2g_slot'.

        iAssert (⌜ Aflag = false ⌝)%I with "[-]" as %->.
        { destruct Aflag; [|done]. iExFalso.
          iDestruct (ghost_vars2_agree with "g_si↦γV g_si↦γV''") as %Contra.
          { set_solver-. } { set_solver-. } inversion Contra. }

        iAssert (⌜ ∃ Vf, last g_vs.*2 = Some Vf ∧ Vf ⊑ V1 ⌝)%I with "[-]" as %Lelastg_vsV1.
        { iDestruct "⊒g_vs_last@V1" as (Vf) "[⊒Vf@V1 %LAST]".
          iEval (rewrite view_at_unfold monPred_at_in) in "⊒Vf@V1".
          iDestruct "⊒Vf@V1" as %LeVfV1. iPureIntro.
          exists Vf. split; [done|]. solve_lat. }

        iFrame "g_si↦γV".
        iExists (g_vs ++ [(Some (genl1 + 3), V1)]),ep,false. iFrame "g_si↦γV' g_si↦γV''".
        iSplitR; last iSplitL "SMI".
        + iPureIntro. split_and!.
          * rewrite lookup_insert. done.
          * unfold not. intros H. apply (f_equal length) in H. rewrite app_length /= in H. lia.
          * intros i j Vi Vj HVi HVj LEij.
            apply lookup_lt_Some in HVj as LTj. rewrite fmap_length app_length /= in LTj.
            destruct (decide (i = j)) as [<-|NEQij].
            { rewrite HVi in HVj. inversion HVj. subst Vj. done. }

            destruct (decide (j = length g_vs)) as [->|NEQj].
            -- rewrite list_lookup_fmap lookup_app_1_eq /= in HVj. inversion HVj. subst Vj. clear HVj.
               rewrite list_lookup_fmap lookup_app_l in HVi; [|lia]. rewrite -list_lookup_fmap in HVi.

               destruct Lelastg_vsV1 as (Vf & LAST & LeVfV1).
               rewrite fmap_last last_lookup' -list_lookup_fmap in LAST.
               eapply (INCview i) in LAST as Le; [|exact HVi|lia]. solve_lat.
            -- rewrite list_lookup_fmap lookup_app_l in HVi; [|lia]. rewrite -list_lookup_fmap in HVi.
               rewrite list_lookup_fmap lookup_app_l in HVj; [|lia]. rewrite -list_lookup_fmap in HVj.
               eapply INCview; try done.
          * intros i j ei ej Hei Hej LEij.
            apply lookup_lt_Some in Hej as LTj. rewrite fmap_length app_length /= in LTj.
            destruct (decide (i = j)) as [<-|NEQij].
            { rewrite Hei in Hej. inversion Hej. subst ej. done. }

            destruct (decide (j = length g_vs)) as [->|NEQj].
            -- rewrite list_lookup_fmap lookup_app_1_eq /= in Hej. inversion Hej. subst ej. clear Hej.
               rewrite list_lookup_fmap lookup_app_l in Hei; [|lia]. rewrite -list_lookup_fmap in Hei.
               eapply UBSSSgenl1; try done.
            -- rewrite list_lookup_fmap lookup_app_l in Hei; [|lia]. rewrite -list_lookup_fmap in Hei.
               rewrite list_lookup_fmap lookup_app_l in Hej; [|lia]. rewrite -list_lookup_fmap in Hej.
               eapply INCepoch; try done.
          * intros i e He. apply lookup_lt_Some in He as LTi. rewrite fmap_length app_length /= in LTi.
            destruct (decide (i = length g_vs)) as [->|NEQi].
            -- rewrite list_lookup_fmap lookup_app_1_eq /= in He. inversion He. subst e. clear He. lia.
            -- rewrite list_lookup_fmap lookup_app_l in He; [|lia]. rewrite -list_lookup_fmap in He.
               eapply Lege2; try done.
        + have [[x1 x2] LASTg_vs'] : is_Some (last g_vs).
          { rewrite last_is_Some. unfold not. intros. subst g_vs. done. }
          iApply big_sepL2_adj_snoc; [done|]. iFrame "SMI".
          repeat iExists _. iSplitR; [done|]. simpl. done.
        + iDestruct "CASE_Aflag" as "[Tok (%& %CONDge' & g_si=ge' & CASE)]".
          iFrame "Tok". iExists _. iFrame "g_si=ge'". iSplitR; [done|].
          iDestruct "CASE" as "[CASE|[CASE|CASE]]".
          * iDestruct "CASE" as "[[%i %Hi] ->]". iLeft. iPureIntro.
            split; [|done]. exists i.
            rewrite list_lookup_fmap_Some in Hi. destruct Hi as [y [Hi EQy]].
            destruct y as [y1 y]. simpl in EQy. subst y1.
            apply lookup_lt_Some in Hi as LTi.
            rewrite list_lookup_fmap lookup_app_l; [|done].
            rewrite Hi. done.
          * iDestruct "CASE" as (??) "[IDX [%EQgenhfen %SuccCond]]".
            iRight. iLeft. repeat iExists _. iFrame "IDX". iPureIntro. split_and!; try done.
            intros vs' Hvs'. apply SuccCond in Hvs' as H.
            destruct H as (i & GEi & CASEi). exists i. split; [done|].
            destruct CASEi as [Hi|Hi]; apply lookup_lt_Some in Hi as LTi; rewrite fmap_length in LTi;
              [left|right]; (rewrite list_lookup_fmap lookup_app_l; [|lia]);
                  rewrite -list_lookup_fmap Hi; done.
          * iDestruct "CASE" as %->. iRight. iRight. done.
      - iSplitL; [|done]. iApply (SlotInfosInner_update_unaffected with "Inner").
        unfold not. intros. subst slot.
        eapply NoDup_lookup in slist2g_si; [|done|exact slist2si]. subst si. done. }

    iEval (rewrite big_sepL_sep) in "BIG". iDestruct "BIG" as "[BIG Res]". iFrame "BIG".
    iDestruct (big_sepL_lookup with "Res") as "H"; [exact slist2g_si|].
    iEval (rewrite decide_True; [|done]) in "H". iFrame "H". }

  (* Re-establish the `GhostEpochInformations` resource *)
  iAssert (GhostEpochInformations sbs γsb γV γeh γgeh γe_nums lBag ge2 slist2 sbvmap2' ∗
    ⎡ (⊤, {[sid g_si]}) ↦P2[γV]{1 / 2 / 2} false ⎤)%I with "[GEI2 g_si↦γV]" as "[GEI2 g_si↦γV]".
  { iDestruct "GEI2" as "(H1 & GEM1 & GEM2 & H2)". iFrame "H1 H2".

    (* Small update lemma of `GE_minus` that can be used in this case *)
    iAssert (□ (∀ ge, GE_minus sbs γsb γV γeh γgeh γe_nums lBag ge slist2 sbvmap2 -∗
      ⎡ (⊤, {[sid g_si]}) ↦P2[γV]{1 / 2 / 2} false ⎤ -∗
      GE_minus sbs γsb γV γeh γgeh γe_nums lBag ge slist2 sbvmap2' ∗
      ⎡ (⊤, {[sid g_si]}) ↦P2[γV]{1 / 2 / 2} false ⎤))%I with "[]" as "#UPD".
    { iModIntro. iIntros (ge) "GEM g_si↦γV".
      iDestruct "GEM" as "(H1 & H2 & H3 & BIG)". iFrame "H1 H2 H3".

      iDestruct (into_big_sepL slist2 g_si with "g_si↦γV") as "[_ BIG']".
      iCombine "BIG BIG'" as "BIG". iEval (rewrite -big_sepL_sep) in "BIG".

      iAssert ([∗ list] si↦slot ∈ slist2, GE_minus_inner sbs γsb γV γeh γgeh γe_nums lBag ge sbvmap2' si slot ∗
        if decide (si = g_si) then ⎡ (⊤, {[sid g_si]}) ↦P2[γV]{1 / 2 / 2} false ⎤ else emp)%I
        with "[BIG]" as "BIG".
      { iApply (big_sepL_impl with "BIG"). iModIntro.
        iIntros (si slot slist2si) "[Inner g_si↦γV]".
        destruct (decide (si = g_si)) as [->|NEQsi]; last first.
        { iSplitL; [|done]. iApply (GE_minus_inner_update_unaffected with "Inner").
          unfold not. intros. subst slot.
          eapply NoDup_lookup in slist2g_si; [|done|exact slist2si]. subst si. done. }

        iDestruct "Inner" as (?) "[g_si↦γV' CASE_Aflag]".
        iDestruct (ghost_vars2_agree with "g_si↦γV g_si↦γV'") as %<-; [set_solver-..|].
        iFrame "g_si↦γV". iExists _. iFrame. iFrame. }

      iEval (rewrite big_sepL_sep) in "BIG". iDestruct "BIG" as "[BIG Res]". iFrame "BIG".
      iDestruct (big_sepL_lookup with "Res") as "H"; [exact slist2g_si|].
      iEval (rewrite decide_True; [|done]) in "H". iFrame "H". }

    iDestruct ("UPD" with "GEM1 g_si↦γV") as "[GEM1 g_si↦γV]".
    iDestruct ("UPD" with "GEM2 g_si↦γV") as "[GEM2 g_si↦γV]".
    iFrame "GEM1 GEM2 g_si↦γV". }

  (* Close the invariant *)
  iModIntro. iSplitL "Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
    Hγav●2 Hγfen●2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2".
  { repeat iExists _. iFrame "Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
      Hγav●2 Hγfen●2 ARE2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2".
    iFrame "HFR2 HFMono2 SRI@Vbrcu GEMI2". iPureIntro. split_and!; try done. }

  iIntros "_". wp_pures. wp_bind FenceSC.

  (* Inv access 3: SC fence for the RAW synchronization *)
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

  iDestruct (OmoSnapOmo_get with "Hγge●3") as "#Hγge◯3".
  iDestruct (OmoAuth_OmoEq_r with "Hγge●3 el1=eln1") as %[geidx3 Hgeidx3].
  iDestruct (view_at_elim with "⊒V1 ⊒Mγge1@V1") as "⊒Mγge1".

  (* Acquire the message view of the global epoch message we've previously read with relaxed ordering *)
  wp_apply (wp_sc_fence_acq_elim with "▽⊒Vl1"); [solve_ndisj|].

  (* Acquire current latest observation in the fence history
    and release our write to slot *)
  iDestruct (sbs.(Slot_SeenSlot) with "Slot") as "#SeenSlot".
  wp_apply (Fence_SC_hist sbs (gen_of geidx3 + 3) (Some (g_si, g_vs ++ [(Some (genl1 + 3), V1)]))
    with "[$Hγfen●3 $HFR3 $HFMono3 $⊒Mγge1 $Hγge◯3]"); [solve_ndisj|..].
  { iEval (rewrite big_sepM_singleton). iFrame "SeenSlot".
    iExists geidx3. iPureIntro. split; [done|]. simpl. lia. } iClear "SeenSlot".
  iIntros (hfen3) "((Hγfen●3 & #HFMono3' & #HFR3') & #HFOhfen3 & %CONDhfen3) #⊒Vl1".
  iDestruct (mono_list_lb_own_get with "Hγfen●3") as "#Hγfen◯3".

  (* Close the invariant *)
  iMod ("Inv_close" with "[Hγinfo●3 Hγptrs●3 Hγeh●3 Hγgeh●3 Hγrs●3 Hγsb●3 Hγrl●3
    Hγav●3 Hγfen●3 GEI3 SI3 UF3 Hγge●3 d₂↦ d↦ d₁↦ API3 RecInfo3 BIG_rL3]") as "_".
  { repeat iExists _. iFrame "Hγinfo●3 Hγptrs●3 Hγeh●3 Hγgeh●3 Hγrs●3 Hγsb●3 Hγrl●3
      Hγav●3 Hγfen●3 ARE3 GEI3 SI3 UF3 Hγge●3 d₂↦ d↦ d₁↦ API3 RecInfo3 BIG_rL3".
    iFrame "HFR3' HFMono3' SRI@Vbrcu GEMI3". iPureIntro. split_and!; try done. }

  iModIntro. wp_pure _ credit:"£". wp_pures.
  rewrite -[Z.to_nat 2]/(2%nat). wp_bind (!ʳˡˣ _)%E.

  (* Inv access 4: validation read *)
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
  iDestruct (OmoAuth_Linearizable with "Hγge●4") as %OMO_GOOD4.
  iDestruct (OmoSnapOmo_get with "Hγge●4") as "#Hγge◯4".
  iDestruct (OmoAuth_OmoEq_r with "Hγge●4 el1=eln1") as %[geidx4 Hgeidx4].
  iDestruct (OmoAuth_OmoSnapOmo with "Hγge●4 Hγge◯1") as %PREomog1omog4.
  iDestruct (OmoAuth_OmoSnapOmo with "Hγge●4 Hγge◯3") as %PREomog3omog4.

  iAssert (⌜ geidx4 = geidx3 ∧ gen_of geidx0 ≤ gen_of geidx3 ⌝)%I with "[-]" as %[-> Legeidx0geidx3].
  { eapply lookup_omo_mono in Hgeidx3 as Hgeidx3'; [|done].
    eapply lookup_omo_inj in OMO_GOOD4 as EQ; [|exact Hgeidx3'|exact Hgeidx4]. subst geidx4. iSplit; [done|].

    iDestruct (big_sepS_elem_of _ _ gev0 with "UBl1") as "ge0≤el1"; [set_solver-|].
    iDestruct (OmoLe_Eq_trans with "ge0≤el1 el1=eln1") as "ge0≤eln1".
    eapply lookup_omo_mono in Hgeidx0 as Hgeidx0'; [|done].
    iDestruct (OmoLe_Le with "Hγge●4 ge0≤eln1") as %Le; [done..|]. done. }

  iAssert (⌜ gen_of geidx3 = genl1 ⌝)%I with "[-]" as %EQgengeidx3.
  { rewrite -lookup_omo_wr_event in Eqgenl1.
    eapply lookup_omo_mono in Eqgenl1 as Eqgenl1'; [|done].
    iDestruct (OmoEq_Eq with "Hγge●4 el1=eln1") as %EQ; [done..|]. done. }

  iCombine "⊒V1 ⊒Vl1" as "⊒V1'".
  iEval (rewrite monPred_in_view_op) in "⊒V1'".
  set V1' := V1 ⊔ Vl1.

  iDestruct "HFOhfen3" as "[H BIGSeenSlot_hfen3]".
  iDestruct "H" as (omog3' geidx3' gev3) "(Hγge◯3' & ⊒gev3 & [%Hgeidx3' %EQgengeidx3'])".
  iAssert (OmoLe γge eln1 gev3)%I with "[-]" as "#eln1≤gev3".
  { destruct CONDhfen3 as [Legeidx3hfen3 _].
    iDestruct (OmoAuth_OmoSnapOmo with "Hγge●4 Hγge◯3'") as %PREomog3'omog4.
    eapply lookup_omo_mono in Hgeidx3' as Hgeidx3''; [|done].
    iApply (OmoLe_get with "Hγge●4"); try done. lia. }

  wp_apply (append_only_loc_relaxed_read with "[$Hγge●4 $d₂↦ $⊒gev3 $⊒V1']"); [solve_ndisj|].
  iIntros (el4 genl4 vl4 Vl4 V4 eVl4 eVln4)
    "(Pures & Hγge●4 & _ & #UBl4 & #el4✓eVl4 & #eln4✓eVln4 & #el4=eln4 & #⊒V4 & #▽⊒Vl4 & #⊒Mγge4@V4 & d₂↦)".
  iDestruct "Pures" as %(Eqgenl4 & eVl4EV & LeV1'V4 & eVln4EV & eVln4SYNC).

  iAssert (⌜ vl4 = #(genl4 + 3)%nat ⌝)%I with "[-]" as %->.
  { iDestruct (big_sepL_lookup with "GEMI4") as "H"; [exact Eqgenl4|].
    iDestruct "H" as (????) "(EINFO & _ & _ & [%EV _])".
    iDestruct (OmoEinfo_agree with "el4✓eVl4 EINFO") as %<-. iClear "EINFO".
    rewrite eVl4EV in EV. inversion EV. done. }

  (* Case analysis: Is validation successful? *)
  destruct (decide (genl4 = genl1)) as [->|NEQgenl4genl1]; last first.
  { (* Validation failed. Retry *)
    (* Close the invariant *)
    iMod ("Inv_close" with "[Hγinfo●4 Hγptrs●4 Hγeh●4 Hγgeh●4 Hγrs●4 Hγsb●4 Hγrl●4
      Hγav●4 Hγfen●4 GEI4 SI4 UF4 Hγge●4 d₂↦ d↦ d₁↦ API4 RecInfo4 BIG_rL4]") as "_".
    { repeat iExists _. iFrame "Hγinfo●4 Hγptrs●4 Hγeh●4 Hγgeh●4 Hγrs●4 Hγsb●4 Hγrl●4
        Hγav●4 Hγfen●4 ARE4 GEI4 SI4 UF4 Hγge●4 d₂↦ d↦ d₁↦ API4 RecInfo4 BIG_rL4". rewrite omo_insert_r_write_op omo_insert_r_length.
      iFrame "HFR4 HFMono4 SRI@Vbrcu GEMI4". iPureIntro. split_and!; try done. }

    iModIntro. wp_pures. rewrite bool_decide_false; [|lia].

    (* Re-establish the loop invariant *)
    iApply ("IH" with "[] [] [] [] [] HΦ †g g_si↦γV g↦ g₁↦ Slot Hγge◯4 el4✓eVl4 ⊒V4 ▽⊒Vl4 [] [] ⊒Mγge1 el4=eln4").
    - iPureIntro. done.
    - iPureIntro. rewrite fmap_app /= Forall_app Forall_singleton. split; [|lia].
      rewrite Forall_lookup. intros i oe Hi. destruct oe as [e|]; [|done].
      rewrite Forall_lookup in CONDgeidx0. apply CONDgeidx0 in Hi as Le. lia.
    - iPureIntro. done.
    - iPureIntro. done.
    - iPureIntro. solve_lat.
    - iModIntro. iExists V1. rewrite fmap_app last_snoc. iSplit; [|done].
      iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. solve_lat.
    - iModIntro. iApply big_sepS_singleton.
      iDestruct (big_sepS_elem_of _ _ gev3 with "UBl4") as "gev3≤el4"; [set_solver-|].
      iApply (OmoLe_trans with "eln1≤gev3 gev3≤el4").
    - iModIntro. iApply (OmoEview_mono_obj with "⊒Mγge4@V4"); set_solver-. }

  (* Validation success. Guard is now activated at epoch `g_e := genl1 + 3`. *)
  set g_e := genl1 + 3.
  iClear "IH".

  iAssert (⌜ el4 = el1 ⌝)%I with "[-]" as %->.
  { rewrite -!lookup_omo_wr_event in Eqgenl1 Eqgenl4.
    eapply lookup_omo_mono in Eqgenl1 as Eqgenl1'; [|done].
    rewrite Eqgenl4 in Eqgenl1'. inversion Eqgenl1'. done. }
  iDestruct (OmoEinfo_agree with "el1✓eVl1 el4✓eVl4") as %<-. iClear "el4✓eVl4".
  rewrite eVl1EV in eVl4EV. inversion eVl4EV. subst Vl4. clear eVl4EV.

  iAssert (⌜ hfen3.(ge_no) = (genl1 + 3)%nat ⌝)%I with "[-]" as %EQgenhfen3.
  { iDestruct (big_sepS_elem_of _ _ gev3 with "UBl4") as "gev3≤el1"; [set_solver-|].
    iDestruct (OmoAuth_OmoSnapOmo with "Hγge●4 Hγge◯3'") as %PRE.
    eapply lookup_omo_mono in Hgeidx3' as Hgeidx3''; [|done].
    iDestruct (OmoLe_Le _ _ _ _ _ _ _ (wr_event genl1) with "Hγge●4 gev3≤el1") as %Le.
    { done. } { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
    simpl in Le. rewrite EQgengeidx3' in Le.
    destruct CONDhfen3 as [Le' _]. rewrite EQgengeidx3 in Le'. iPureIntro. lia. }

  iAssert (⌜ hfen3.(slot_obs) !! g_si = Some (g_vs ++ [(Some (genl1 + 3)%nat, V1)]) ⌝)%I
    with "[-]" as %Hfen3g_si.
  { destruct CONDhfen3 as [_ (vs & hfen3g_si & PRE)].
    iDestruct (big_sepM_lookup with "BIGSeenSlot_hfen3") as "H"; [exact hfen3g_si|].
    iDestruct "H" as (?) "SeenSlot".

    iDestruct (sbs.(SlotBag_lookup) with "Hγsb●4 Slot") as %[slist4g_si sbvmap4g_slot].
    iDestruct (sbs.(Slot_SeenSlot) with "Slot") as "#SeenSlot'".
    iDestruct (sbs.(SeenSlot_valid) with "SeenSlot SeenSlot'") as %[-> _].
    iDestruct (sbs.(SlotBag_SeenSlot) with "Hγsb●4 SeenSlot") as %[_ H].
    destruct H as (vs' & sbvmap4g_slot' & PRE').
    rewrite sbvmap4g_slot in sbvmap4g_slot'. inversion sbvmap4g_slot'. subst vs'. clear sbvmap4g_slot'.

    have EQ : vs = g_vs ++ [(Some g_e, V1)].
    { eapply prefix_length_eq; [done|].
      apply prefix_length in PRE. done. }
    subst vs. done. }

  (* Prove that we've successfully validated at epoch either `ge4 - 1` or `ge4` *)
  iAssert (⌜ ge4 - 1 ≤ g_e ≤ ge4 ⌝)%I with "[-]" as %CONDvalidepoch.
  { apply lookup_lt_Some in Eqgenl4 as LTgenl1. rewrite -omo_write_op_length in LTgenl1.
    iSplit; [|iPureIntro; lia].
    destruct (le_lt_dec (ge4 - 1) g_e) as [LE|LT]; [done|]. iExFalso.

    have [ssel4 Eqssgenl4] : is_Some (omo_write_op omog4 !! (genl1 + 2)).
    { rewrite lookup_lt_is_Some -omo_write_op_length. lia. }

    iDestruct (big_sepL_lookup with "GEMI4") as "H"; [exact Eqssgenl4|].
    iDestruct "H" as (????) "(_ & _ & H & _)". clear eV Vm ehistF gehistF.
    iEval (rewrite (_: genl1 + 2 = S (genl1 + 1)); [|lia]) in "H".
    iDestruct "H" as (fidx hfen) "(IDXfidx & %EQgenhfen & COND)".
    rewrite (_: S (genl1 + 1) + 2 = genl1 + 4) in EQgenhfen; [|lia].

    iDestruct (mono_list_idx_own_get (length Hfen3) with "Hγfen◯3") as "IDX".
    { rewrite lookup_app_1_eq. done. }
    iApply (old_slot_set_blocks_may_advance with "IDX IDXfidx HFMono4 Hγfen●4 Hγsb●4 Slot []").
    - lia.
    - done.
    - iIntros (vs Hg_si).
      iDestruct ("COND" $! g_si vs with "[]") as "H"; [done|].
      iDestruct "H" as (??) "[SeenSlot %COND]".
      rewrite (_: S (genl1 + 1) + 2 = hfen.(ge_no)) in COND; [|lia].
      repeat iExists _. iFrame "SeenSlot". iPureIntro. done. }

  (* Get observation of finalized events. We've already have enough view to get them
     because we performed SC fence after relaxed read of global epoch *)
  iAssert (∃ ehistF gehistF,
    epoch_history_finalized γeh ehistF ∗
    epoch_history_finalized γgeh gehistF ∗
    ⌜ length ehistF = (g_e - 1)%nat ∧ length gehistF = (g_e - 1)%nat ⌝)%I
    with "[-]" as (ehistF gehistF) "(#eGf & #geGf & [%EQlenehistF %EQlengehistF])".
  { iDestruct (big_sepL_lookup with "GEMI4") as "H"; [exact Eqgenl4|].
    iDestruct "H" as (????) "(EINFO & F & _ & (%EV & %EQ1 & %EQ2))".
    iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
    rewrite eVl1EV in EV. inversion EV. subst Vm. clear EV.
    iDestruct (view_at_elim with "⊒Vl1 F") as "[F1 F2]".
    repeat iExists _. iFrame "F1 F2". iPureIntro.
    rewrite (_: g_e - 1 = genl1 + 2); [|lia]. done. }

  (* Take necessary resources to create `BaseGuard` from the invariants `GhostEpochInformations` and `SlotInfos`.
     1. Update `_ ↦p2[γV] false` to `true` to signal that this guard is currently activated
     2. Get ⎡ toks ... ⎤ resource to get the permission to access guard-protected resources in the future. *)
  iDestruct (sbs.(SlotBag_lookup) with "Hγsb●4 Slot") as %[slist4g_si sbvmap4g_slot].
  iAssert (|==> epoch_history_guard γeh g_e g_si ∗ epoch_history_guard γgeh g_e g_si ∗
    ⎡ (sid g_e, sid g_si) ↦p2[γV]{ 1/2/2 } true ⎤ ∗
    ⎡ (⊤∖{[sid g_e]}, {[sid g_si]}) ↦P2[γV]{ 1/2/2 } false ⎤ ∗
    ⎡ mono_nats_auth γe_nums {[sid g_si]} (1/2/2) g_e ⎤ ∗
    ⎡ toks γtok (⊤ ∖ (gset_to_coPset (fold_hist ehistF))) {[sid g_si]} ⎤ ∗
    GhostEpochInformations sbs γsb γV γeh γgeh γe_nums lBag ge4 slist4 sbvmap4 ∗
    SlotInfos γV γtok γeh γe_nums γfen slist4 sbvmap4 ge4 ∗
    ⎡ mono_list_auth_own γfen 1 Hfen4 ⎤ ∗
    sbs.(SlotBag) γsb lBag sbvmap4 slist4 ∗
    sbs.(Slot) γsb lBag g_slot g_si (g_vs ++ [(Some g_e, V1)]))%I
    with "[g_si↦γV GEI4 SI4 Hγfen●4 Hγsb●4 Slot]" as ">(eG & geG & g_si↦γV & g_si↦γV' & g_si=g_e & Tok &
      GEI4 & SI4 & Hγfen●4 & Hγsb●4 & Slot)".
  { destruct (decide (g_e = ge4)) as [EQg_e|NEQg_e].
    - (* Guard is activated at latest epoch *)
      iDestruct "GEI4" as "(GEI4a & GEI4b & GEI4c & GEI4d)".
      iDestruct "GEI4c" as "(GEI4c₁ & GEI4c₂ & GEI4c₃ & GEI4c₄)".
      iDestruct (big_sepL_lookup_acc with "GEI4c₄") as "[H GEI4c₄]"; [exact slist4g_si|].
      iDestruct "H" as (?) "[g_si↦γV' CASE_Aflag]".
      iDestruct (ghost_vars2_agree with "g_si↦γV g_si↦γV'") as %<-; [set_solver-..|].

      iDestruct "SI4" as (reclaimable4) "(SI4a & SI4b & SI4c & SI4d & SI4e)".
      iDestruct (big_sepL_lookup_acc with "SI4e") as "[H SI4e]"; [exact slist4g_si|].
      iDestruct "H" as (???) "((%Hlookup & %Ng_vs' & %INCview & %INCepoch & %UBge4) & SMI &
        g_si↦γV'' & g_si↦γV''' & CASE_Aflag')".
      rewrite sbvmap4g_slot in Hlookup. inversion Hlookup. subst vs. clear Hlookup.
      iDestruct (ghost_vars2_agree with "g_si↦γV g_si↦γV'''") as %<-; [set_solver-..|].

      (* Prove that we already have enough view to get epoch_history_guard *)
      iAssert (epoch_history_guard γeh g_e g_si ∗
        epoch_history_guard γgeh g_e g_si ∗ sbs.(SlotBag) γsb lBag sbvmap4 slist4)%I
        with "[CASE_Aflag Hγsb●4]" as "(eG & geG & Hγsb●4)".
      { iDestruct "CASE_Aflag" as (Vb) "[G@Vb VbInv]".
        iDestruct "VbInv" as "[-> | (%vs & SeenSlot & (%i & %Hi & %HSi))]".
        { iDestruct (view_at_mono_2 _ V4 with "G@Vb") as "G"; [done|].
          iDestruct (view_at_elim with "⊒V4 G") as "G". rewrite -EQg_e. iFrame "Hγsb●4 G". }

        (* Use monotonicity of views *)
        iDestruct (SlotBag_SeenSlot_obj' with "Hγsb●4 SeenSlot") as %[_ H].
        destruct H as (vs' & Hvs' & PRE).
        rewrite sbvmap4g_slot in Hvs'. inversion Hvs'. subst vs'. clear Hvs'.
        apply lookup_lt_Some in HSi as LTSi.
        apply prefix_length in PRE as LElen. rewrite app_length /= in LElen.

        have Le : Vb ⊑ V1.
        { eapply (INCview (S i) (length g_vs)); [..|lia].
          - eapply prefix_lookup_Some in HSi; [|exact PRE].
            rewrite list_lookup_fmap HSi. done.
          - rewrite list_lookup_fmap lookup_app_1_eq. done. }

        iDestruct (view_at_mono_2 _ V1 with "G@Vb") as "G"; [done|].
        iDestruct (view_at_elim with "⊒V1 G") as "G". rewrite -EQg_e. iFrame "Hγsb●4 G". }

      (* Take ⎡ toks γtok ... ⎤ *)
      set finalized := gset_to_coPset (fold_hist ehistF).
      iAssert (⌜ reclaimable4 ⊆ finalized ⌝)%I with "[-]" as %Subreclaimable4.
      { iDestruct "SI4a" as (? ehistF') "[#eGf'@Vb [%LElen ->]]".
        rewrite -gset_to_coPset_subset.
        iAssert (⌜ take (ge4 - 2) ehistF' `prefix_of` ehistF ⌝)%I with "[-]" as %?;
          [|iPureIntro; by apply fold_hist_prefix].

        iDestruct (epoch_history_finalized_valid_obj_1 with "eGf'@Vb eGf") as %CASE.
        destruct CASE as [PRE|PRE].
        - have PREehistF : ehistF `prefix_of` ehistF by done.
          eapply (prefix_weak_total ehistF (take (ge4 - 2) ehistF') ehistF) in PREehistF as CASE; last first.
          { etransitivity; [|exact PRE]. apply prefix_take. }
          destruct CASE as [PRE'|PRE']; [|done]. exfalso.
          apply prefix_length in PRE' as LE. rewrite take_length in LE. lia.
        - eapply (prefix_weak_total ehistF (take (ge4 - 2) ehistF') ehistF')
            in PRE as CASE; [|apply prefix_take].
          destruct CASE as [PRE'|PRE']; [|done]. exfalso.
          apply prefix_length in PRE' as LE. rewrite take_length in LE. lia. }

      iDestruct "CASE_Aflag'" as "[Tok g_si=ge']".
      iDestruct (toks_delete_1 _ _ _ (⊤ ∖ finalized) with "Tok") as "Tok"; [set_solver +Subreclaimable4|].
      iEval (rewrite top_diff_twice) in "Tok".
      iDestruct "Tok" as "[Tok Tok']".

      (* Update aliveness flag (γV) *)
      iCombine "g_si↦γV'' g_si↦γV'''" as "g_si↦γV''".
      iEval (rewrite ghost_vars2_union_1; [|set_solver-]; simpl) in "g_si↦γV''".
      rewrite (_: ⊤ ∖ {[ep]} ∪ {[ep]} = ⊤ ∖ {[sid g_e]} ∪ {[sid g_e]}); last first.
      { rewrite !top_diff_singleton_join_singleton. done. }
      iEval (rewrite -ghost_vars2_union_1; [|set_solver-]) in "g_si↦γV''".
      iDestruct "g_si↦γV''" as "[g_si↦γV'' g_si↦γV''']".

      iEval (rewrite -(top_diff_singleton_join_singleton (sid g_e))) in "g_si↦γV".
      iEval (rewrite -ghost_vars2_union_1; [|set_solver-]) in "g_si↦γV".
      iDestruct "g_si↦γV" as "[g_si↦γV g_si↦γV'''']".

      rewrite -!EQg_e.
      iCombine "g_si↦γV''' g_si↦γV''''" as "g_si↦γV'''".
      iCombine "g_si↦γV' g_si↦γV'''" as "g_si↦γV'".
      iMod (ghost_vars2_update true with "g_si↦γV'") as "[g_si↦γV' [g_si↦γV''' g_si↦γV'''']]".

      (* Update mono_nats resource if necessary *)
      iAssert (|==> ⎡ mono_nats_auth γe_nums {[sid g_si]} 1 g_e ⎤)%I with "[g_si=ge']" as ">g_si=g_e".
      { iDestruct "g_si=ge'" as (?) "(%CONDge' & g_si=ge' & _)".
        destruct (decide (ge' = g_e)) as [->|NEQge'].
        - iModIntro. iFrame "g_si=ge'".
        - iMod (mono_nats_auth_update g_e with "g_si=ge'") as "[g_si=g_e _]"; [lia|].
          iModIntro. iFrame "g_si=g_e". }
      iDestruct "g_si=g_e" as "[g_si=g_e [g_si=g_e' g_si=g_e'']]".

      (* Restore the invariants *)
      iDestruct ("GEI4c₄" with "[g_si=g_e g_si↦γV']") as "GEI4c₄".
      { repeat iExists _. iFrame "g_si↦γV' g_si=g_e". iPureIntro.
        eexists. split; [done|]. rewrite fmap_app last_snoc. done. }
      iAssert (GhostEpochInformations sbs γsb γV γeh γgeh γe_nums lBag g_e slist4 sbvmap4)%I
        with "[GEI4a GEI4b GEI4c₁ GEI4c₂ GEI4c₃ GEI4c₄ GEI4d]" as "GEI4"; [iFrame|].

      iDestruct ("SI4e" with "[SMI Tok g_si↦γV'' g_si↦γV''' g_si=g_e']") as "SI4e".
      { repeat iExists _. iFrame "SMI g_si↦γV'' g_si↦γV'''". iSplitR.
        { iPureIntro. split_and!; try done. rewrite {2}EQg_e. done. }
        repeat iExists _. iSplitR.
        { iDestruct (view_at_intro with "eGf") as (Vb) "[_ eGf@Vb]".
          iExists _. iFrame "eGf@Vb". }
        rewrite (_: length ehistF + 1 = g_e); [|lia].
        iFrame "Tok g_si=g_e'".
        iDestruct (mono_list_idx_own_get (length Hfen3) with "Hγfen◯3") as "IDX".
        { rewrite lookup_app_1_eq. done. }
        iFrame "IDX". iPureIntro. rewrite fmap_app last_snoc. split_and!; try done. }
      iAssert (SlotInfos γV γtok γeh γe_nums γfen slist4 sbvmap4 g_e)%I with
        "[SI4a SI4b SI4c SI4d SI4e]" as "SI4"; [iFrame|].

      iModIntro. iFrame.
    - (* Guard is activated at epoch `ge4 - 1` *)
      have EQg_e : g_e = ge4 - 1 by lia.
      (* FIXME: many parts of this proof are duplicated from above *)
      iDestruct "GEI4" as "(GEI4a & GEI4b & GEI4c & GEI4d)".
      iDestruct "GEI4b" as "(GEI4b₁ & GEI4b₂ & GEI4b₃ & GEI4b₄)".
      iDestruct (big_sepL_lookup_acc with "GEI4b₄") as "[H GEI4b₄]"; [exact slist4g_si|].
      iDestruct "H" as (?) "[g_si↦γV' CASE_Aflag]".
      iDestruct (ghost_vars2_agree with "g_si↦γV g_si↦γV'") as %<-; [set_solver-..|].

      iDestruct "SI4" as (reclaimable4) "(SI4a & SI4b & SI4c & SI4d & SI4e)".
      iDestruct (big_sepL_lookup_acc with "SI4e") as "[H SI4e]"; [exact slist4g_si|].
      iDestruct "H" as (???) "((%Hlookup & %Ng_vs' & %INCview & %INCepoch & %UBge4) & SMI &
        g_si↦γV'' & g_si↦γV''' & CASE_Aflag')".
      rewrite sbvmap4g_slot in Hlookup. inversion Hlookup. subst vs. clear Hlookup.
      iDestruct (ghost_vars2_agree with "g_si↦γV g_si↦γV'''") as %<-; [set_solver-..|].

      (* Prove that we already have enough view to get epoch_history_guard *)
      iAssert (epoch_history_guard γeh g_e g_si ∗
        epoch_history_guard γgeh g_e g_si ∗ sbs.(SlotBag) γsb lBag sbvmap4 slist4)%I
        with "[CASE_Aflag Hγsb●4]" as "(eG & geG & Hγsb●4)".
      { iDestruct "CASE_Aflag" as (Vb) "[G@Vb VbInv]".
        iDestruct "VbInv" as "[-> | (%vs & SeenSlot & (%i & %Hi & %HSi))]".
        { iDestruct (view_at_mono_2 _ V4 with "G@Vb") as "G"; [done|].
          iDestruct (view_at_elim with "⊒V4 G") as "G". rewrite -EQg_e. iFrame "Hγsb●4 G". }

        (* Use monotonicity of views *)
        iDestruct (SlotBag_SeenSlot_obj' with "Hγsb●4 SeenSlot") as %[_ H].
        destruct H as (vs' & Hvs' & PRE).
        rewrite sbvmap4g_slot in Hvs'. inversion Hvs'. subst vs'. clear Hvs'.
        apply lookup_lt_Some in HSi as LTSi.
        apply prefix_length in PRE as LElen. rewrite app_length /= in LElen.

        have Le : Vb ⊑ V1.
        { eapply (INCview (S i) (length g_vs)); [..|lia].
          - eapply prefix_lookup_Some in HSi; [|exact PRE].
            rewrite list_lookup_fmap HSi. done.
          - rewrite list_lookup_fmap lookup_app_1_eq. done. }

        iDestruct (view_at_mono_2 _ V1 with "G@Vb") as "G"; [done|].
        iDestruct (view_at_elim with "⊒V1 G") as "G". rewrite -EQg_e. iFrame "Hγsb●4 G". }

      (* Take ⎡ toks γtok ... ⎤ *)
      set finalized := gset_to_coPset (fold_hist ehistF).
      iAssert (⌜ reclaimable4 ⊆ finalized ⌝)%I with "[-]" as %Subreclaimable4.
      { iDestruct "SI4a" as (? ehistF') "[#eGf'@Vb [%LElen ->]]".
        rewrite -gset_to_coPset_subset.
        iAssert (⌜ take (ge4 - 2) ehistF' `prefix_of` ehistF ⌝)%I with "[-]" as %?;
          [|iPureIntro; by apply fold_hist_prefix].

        iDestruct (epoch_history_finalized_valid_obj_1 with "eGf'@Vb eGf") as %CASE.
        destruct CASE as [PRE|PRE].
        - have PREehistF : ehistF `prefix_of` ehistF by done.
          eapply (prefix_weak_total ehistF (take (ge4 - 2) ehistF') ehistF) in PREehistF as CASE; last first.
          { etransitivity; [|exact PRE]. apply prefix_take. }
          destruct CASE as [PRE'|PRE']; [|done].
          have EQ : ehistF = take (ge4 - 2) ehistF'.
          { eapply prefix_length_eq; [done|].
            apply prefix_length in PRE' as LE.
            rewrite take_length in LE.
            rewrite take_length. lia. }
          subst ehistF. iPureIntro. done.
        - eapply (prefix_weak_total ehistF (take (ge4 - 2) ehistF') ehistF')
            in PRE as CASE; [|apply prefix_take].
          destruct CASE as [PRE'|PRE']; [|done].
          have EQ : ehistF = take (ge4 - 2) ehistF'.
          { eapply prefix_length_eq; [done|].
            apply prefix_length in PRE' as LE.
            rewrite take_length in LE.
            rewrite take_length. lia. }
          subst ehistF. iPureIntro. done. }

      iDestruct "CASE_Aflag'" as "[Tok g_si=ge']".
      iDestruct (toks_delete_1 _ _ _ (⊤ ∖ finalized) with "Tok") as "Tok"; [set_solver +Subreclaimable4|].
      iEval (rewrite top_diff_twice) in "Tok".
      iDestruct "Tok" as "[Tok Tok']".

      (* Update aliveness flag (γV) *)
      iCombine "g_si↦γV'' g_si↦γV'''" as "g_si↦γV''".
      iEval (rewrite ghost_vars2_union_1; [|set_solver-]; simpl) in "g_si↦γV''".
      rewrite (_: ⊤ ∖ {[ep]} ∪ {[ep]} = ⊤ ∖ {[sid g_e]} ∪ {[sid g_e]}); last first.
      { rewrite !top_diff_singleton_join_singleton. done. }
      iEval (rewrite -ghost_vars2_union_1; [|set_solver-]) in "g_si↦γV''".
      iDestruct "g_si↦γV''" as "[g_si↦γV'' g_si↦γV''']".

      iEval (rewrite -(top_diff_singleton_join_singleton (sid g_e))) in "g_si↦γV".
      iEval (rewrite -ghost_vars2_union_1; [|set_solver-]) in "g_si↦γV".
      iDestruct "g_si↦γV" as "[g_si↦γV g_si↦γV'''']".

      rewrite -!EQg_e.
      iCombine "g_si↦γV''' g_si↦γV''''" as "g_si↦γV'''".
      iCombine "g_si↦γV' g_si↦γV'''" as "g_si↦γV'".
      iMod (ghost_vars2_update true with "g_si↦γV'") as "[g_si↦γV' [g_si↦γV''' g_si↦γV'''']]".

      (* Get mono_nats resource. Need to prove that it did not increase to `ge4` *)
      iDestruct "g_si=ge'" as (ge') "(%CONDge' & g_si=ge' & CASE)".
      iDestruct "CASE" as "[CASE|[CASE|->]]".
      { iExFalso. iDestruct "CASE" as "[[%i %Hi] ->]".
        apply lookup_lt_Some in Hi as LTi. rewrite fmap_length app_length /= in LTi.
        eapply (INCepoch i (length g_vs)) in Hi as H; [..|lia]; last first.
        { rewrite list_lookup_fmap lookup_app_1_eq. done. } lia. }
      { iExFalso. iDestruct "CASE" as (fidx hfen) "[IDXfidx [%EQgenhfen %SuccCond]]".
        iDestruct (sbs.(Slot_SeenSlot) with "Slot") as "#SeenSlot".
        iDestruct (mono_list_idx_own_get (length Hfen3) with "Hγfen◯3") as "IDX".
        { rewrite lookup_app_1_eq. done. }

        iApply (old_slot_set_blocks_may_advance with "IDX IDXfidx HFMono4 Hγfen●4 Hγsb●4 Slot []"); [lia|done|].
        iIntros (vs' hfeng_si). apply SuccCond in hfeng_si as H.
        destruct H as (i & GEi & CASEi). repeat iExists _. iSplitL.
        { iDestruct (view_at_intro with "SeenSlot") as (Vb) "[_ SeenSlot']".
          repeat iExists _. iFrame "SeenSlot'". }
        iPureIntro. rewrite EQgenhfen. split_and!; try done. }
      iDestruct "g_si=ge'" as "[g_si=g_e [g_si=g_e' g_si=g_e'']]".

      (* Restore the invariants *)
      iDestruct ("GEI4b₄" with "[g_si=g_e g_si↦γV']") as "GEI4b₄".
      { repeat iExists _. iFrame "g_si↦γV' g_si=g_e". iPureIntro.
        eexists. split; [done|]. rewrite fmap_app last_snoc. done. }
      iAssert (GhostEpochInformations sbs γsb γV γeh γgeh γe_nums lBag ge4 slist4 sbvmap4)%I
        with "[GEI4a GEI4b₁ GEI4b₂ GEI4b₃ GEI4b₄ GEI4c GEI4d]" as "GEI4".
        { iFrame. rewrite -EQg_e. iFrame. }

      iDestruct ("SI4e" with "[SMI Tok g_si↦γV'' g_si↦γV''' g_si=g_e']") as "SI4e".
      { repeat iExists _. iFrame "SMI g_si↦γV'' g_si↦γV'''". iSplitR; [done|].
        repeat iExists _. iSplitR.
        { iDestruct (view_at_intro with "eGf") as (Vb) "[_ eGf@Vb]".
          iExists _. iFrame "eGf@Vb". }
        rewrite (_: length ehistF + 1 = g_e); [|lia].
        iFrame "Tok g_si=g_e'".
        iDestruct (mono_list_idx_own_get (length Hfen3) with "Hγfen◯3") as "IDX".
        { rewrite lookup_app_1_eq. done. }
        iFrame "IDX". iPureIntro. rewrite fmap_app last_snoc. split_and!; try done. }
      iAssert (SlotInfos γV γtok γeh γe_nums γfen slist4 sbvmap4 ge4)%I with
        "[SI4a SI4b SI4c SI4d SI4e]" as "SI4".
        { iFrame. rewrite -EQg_e. iFrame. }

      iModIntro. iFrame. }

  (* Create an internal resource needed to create `BaseGuard` before closing the invariant *)
  iAssert ([∗ set] a ∈ fold_hist ehistF, ∃ Vb, ⊒Vb ∗ ⎡ a ↪[γav]□ Vb ⎤)%I with "[-]" as "#BIGrV".
  { iApply big_sepS_forall. iIntros (a aIN).
    iDestruct (epoch_history_finalized_prefix with "Hγeh●4 eGf") as %PRE.
    have IN : a ∈ dom MaV4.
    { rewrite EQdomMaV4 elem_of_fold_hist.
      rewrite elem_of_fold_hist in aIN. destruct aIN as (e & Ie & HIe & IN).
      exists e,Ie. split; [|done]. eapply prefix_lookup_Some; [exact HIe|].
      etransitivity; [exact PRE|]. apply prefix_take. }

    rewrite elem_of_dom in IN. destruct IN as [Vb H].
    iDestruct (big_sepM_lookup with "ARE4") as "H"; [exact H|].
    iDestruct "H" as "[a↪γav a✓γeh]".
    iDestruct (epoch_history_finalized_acc with "eGf a✓γeh") as "⊒Vb"; [done|].
    iExists _. iFrame "⊒Vb a↪γav". }

  (* Close the invariant *)
  iMod ("Inv_close" with "[Hγinfo●4 Hγptrs●4 Hγeh●4 Hγgeh●4 Hγrs●4 Hγsb●4 Hγrl●4
    Hγav●4 Hγfen●4 GEI4 SI4 UF4 Hγge●4 d₂↦ d↦ d₁↦ API4 RecInfo4 BIG_rL4]") as "_".
  { repeat iExists _. iFrame "Hγinfo●4 Hγptrs●4 Hγeh●4 Hγgeh●4 Hγrs●4 Hγsb●4 Hγrl●4
      Hγav●4 Hγfen●4 ARE4 GEI4 SI4 UF4 Hγge●4 d₂↦ d↦ d₁↦ API4 RecInfo4 BIG_rL4". rewrite omo_insert_r_write_op omo_insert_r_length.
    iFrame "HFR4 HFMono4 SRI@Vbrcu GEMI4". iPureIntro. split_and!; try done. }

  (* Allocate ghost resource for activated guard *)
  iMod (@ghost_map_alloc_empty _ loc aid) as (γg) "Hγg".

  (* Finish the execution *)
  iModIntro. wp_pures. rewrite bool_decide_true; [|done]. wp_pures. iApply ("HΦ" $! _ (fold_hist ehistF)).

  (* Create `BaseGuard` resource *)
  iAssert (RcuDomain N sbs rls γd d)%I with "[]" as "D"; [iExists _; iFrame "⊒Vbrcu Inv"|].
  iAssert (SeenEpochByGuardOp γge γges (g_vs ++ [(Some g_e, V1)]))%I with "[-]" as "#⊒g_vs".
  { repeat iExists _. iFrame "Hγge◯4 ⊒Mγge1". iPureIntro. split; [done|].
    rewrite fmap_app /= Forall_app Forall_singleton. split; [|lia].
    rewrite Forall_lookup. intros i oe Hi. destruct oe as [e|]; [|done].
    rewrite Forall_lookup in CONDgeidx0. apply CONDgeidx0 in Hi as Le. lia. }
  iAssert (SeenLastReleaseView (g_vs ++ [(Some g_e, V1)]))%I with "[-]" as "#⊒g_vs_last".
  { repeat iExists _. iFrame "⊒V1". iPureIntro. rewrite fmap_app last_snoc. done. }
  iAssert (GuardActivateSuccess γfen g_si (g_vs ++ [(Some (genl1 + 3), V1)]) (genl1 + 3))%I with "[-]" as "#GAS".
  { iDestruct (mono_list_idx_own_get (length Hfen3) with "Hγfen◯3") as "IDX".
    { rewrite lookup_app_1_eq. done. }
    repeat iExists _. iFrame "IDX". iPureIntro. split; [|done]. lia. }

  repeat iExists _. iSplitR; [done|]. rewrite shift_0.
  rewrite (_: ⊤ ∖ gset_to_coPset (fold_hist ehistF) ∖ gset_to_coPset (range ∅)
              = ⊤ ∖ gset_to_coPset (fold_hist ehistF)); last first.
  { rewrite range_empty gset_to_coPset_empty. set_solver-. }
  iFrame. iFrame "D ⊒g_vs ⊒g_vs_last GAS eGf geGf BIGrV". rewrite big_sepM_empty.
  iPureIntro. rewrite fmap_app last_snoc. split_and!; try done; lia.
Qed.

End rcu_guard_activate.
