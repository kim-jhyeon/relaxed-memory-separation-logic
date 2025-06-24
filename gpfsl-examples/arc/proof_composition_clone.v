From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.algebra Require Import lib.mono_list.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.bi Require Import fractional.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.examples.algebra Require Import mono_list_list.
From gpfsl.examples.logic Require Import mono_list saved_vprop.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc.
From gpfsl.examples.arc Require Import code spec_composition proof_composition_def_lemma.

Require Import iris.prelude.options.

Local Instance frame_exist_instantiate_disabled :
  FrameInstantiateExistDisabled := {}.

Section Arc.
Context `{!noprolG Σ, !atomicG Σ, !arcG Σ}.

Local Notation iProp := (iProp Σ).
Local Notation vProp := (vProp Σ).
Local Open Scope nat_scope.

Implicit Types
  (γg γn γnl γs γsa γwa γb γm γes γss γew γsw γu γd γl γul : gname) (qs qw qsa qwa : Qp) (alive : bool)
  (omo omos omow : omoT) (l : loc) (mos mow : list loc_state)
  (stlist : list arc_state) (st stf : arc_state)
  (eV : omo_event arc_event) (eVl eVs : omo_event loc_event)
  (E : history arc_event) (Es Ew : history loc_event)
  (arcs sarc warc : gmap event_id ainfo_type)
  (ainfo : ainfo_type)
  (sdom wdom adom upds dgds lcks ulcks : gset event_id)
  .

Local Tactic Notation "gname_agree" "with" constr(Hs) :=
  iDestruct (ArcGname_agree with Hs) as %(<- & <- & <- & <- & <- & <- & <- & <- & <- & <- & <- & <-).

Lemma clone_arc_spec :
  clone_arc_spec' code.clone_arc ArcInv StrongArc.
Proof.
  intros N DISJ l tid γg q M e V0 P1 P2. iIntros "%PasFrac #⊒V0 SArc" (Φ) "AU".
  iDestruct "SArc" as (??????????) "(%&%&%&%&%&%& #HN & #AInv & #⊒M & #⊒Ms & #⊒Mw & #e✓eV & #⊒ainfo & Hγb & e↪ainfo &
    (-> & %Hainfo2 & %eM & %eVEV & %SubainfoM & %SubainfoMw))".
  iLöb as "IH" forall (ainfo Hainfo2 SubainfoM SubainfoMw) "⊒ainfo". wp_lam. wp_bind (!ʳˡˣ_)%E.

  (* Inv access 1 *)
  iInv "AInv" as "H" "Hclose".
  iDestruct "H" as (?? γs1 ???????) "(%&%&%& %sarc1 & %warc1 & %qsa1 & %qwa1 & %alive1 & %E1 & %Es1 & %Ew1 & %omo1 & %omos1 &
    %omow1 & %stlist1 & %mos1 & %mow1 & %Mono1 & >HN' & >M●1 & >Ms●1 & >Mw●1 & >Hγsa1 & >Hγwa1 & >Hγb1 & >Hγm1 & Alive1)".
  gname_agree with "HN HN'". iClear "HN'".
  iDestruct (ghost_var_agree with "Hγb Hγb1") as %<-.

  iDestruct (OmoEview_update with "M●1 ⊒M ⊒Mw") as (Mw') "(M●1 & #⊒Mw' & M⊢Mw' & %SubMwMw')".
  iDestruct (OmoEview_update with "M●1 ⊒M ⊒Ms") as (Ms') "(M●1 & #⊒Ms' & M⊢Ms' & %SubMsMs')".
  iCombine "⊒V0 ⊒ainfo" as "⊒V0'". rewrite monPred_in_view_op. set V0' := V0 ⊔ ainfo.1.1.1.2.
  iCombine "⊒M ⊒Ms ⊒Mw ⊒ainfo ⊒Mw' ⊒Ms'" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0'") as (V0'')
    "(#⊒V0'' & %LeV0'V0'' & (#⊒M@V0'' & #⊒Ms@V0'' & #⊒Mw@V0'' & #⊒ainfo@V0'' & #⊒Mw'@V0'' & #⊒Ms'@V0''))". iClear "RES".

  iDestruct "Alive1" as (Vbs1 Vbw1 ty1 uf1 stf1 esf1 ewf1 eVsf1 eVwf1 nsf1) "(%zwf1 & %Vsf1 & %Vwf1 & %Vp1 & %qsa1a & %qsa1b & %qu1 & %qd1 & %upds1 &
    %dgds1 & %lcks1 & %ulcks1 & >#AllEvents1 & >#AllStrongs1 & >#AllWeaks1 & >omos↦1 & >omow↦1 & >Hγu1 & >Hγd1 & >Hγl1 & >Hγul1 &
    >#AllLocks1 & [>#⊒upds1@Vwf1 >#⊒ulcks1@Vwf1] & >#esf1✓eVsf1 & >#ewf1✓eVwf1 & Hnsf1 & P2 & Hty1 & >#⊒stf1s@Vsf1 & >#⊒stf1w@Vwf1 & >Pures)".
  iDestruct "Pures" as %(Subuf1 & LASTesf1 & LASTewf1 & eVsf1EV & eVwf1EV & Hqsa1 & Hqwa1 & VALsarc1 & VALwarc1 & VALsarcwarc1 & SeenClone1 &
    SeenWeakClone1 & HInitWrite1 & LASTstf1 & DOMsarc1 & DOMwarc1 & EQqsa1 & Alive1 & VALeid1 & LeVbs1Vbw1 & GeVsf1 & GeVwf1 &
    SeenUpgrade1 & SeenDowngrade1 & SeenUnlock1 & LEsarc1 & LEwarc1 & VALstlist1 & LeVsf1 & EQnsf1).

  wp_apply (append_only_loc_relaxed_read with "[$Ms●1 $⊒Ms' $omos↦1 $⊒V0'']"); [solve_ndisj|].
  iIntros (es1 gens1 vs1 Vs1 V1 eVs1 eVsn1) "(Pures & Ms●1 & RCOMMIT & #MAXes1 & #es1✓eVs1 & #esn1✓eVsn1 & #es1=esn1 & #⊒V1 & _ & #⊒Ms1@V1 & omos↦1)".
  iDestruct "Pures" as %(Hgens1 & eVs1EV & LeV0''V1 & eVsn1EV & eVsn1SYNC).

  iDestruct (big_sepL_lookup with "AllStrongs1") as (e1 st1 eVs1')
    "(e1↦es1 & e1⊒es1 & e1↪st1 & es1✓eVs1' & MONO✓e1 & %eVs1'EV & Hgens1)"; [exact Hgens1|].
  iDestruct (OmoEinfo_agree with "es1✓eVs1 es1✓eVs1'") as %<-.
  rewrite eVs1EV /= in eVs1'EV. subst vs1.

  set ainfo1 := (ainfo.1.1.1.1, ainfo.1.1.1.2 ⊔ V1, ainfo.1.1.2, ainfo.1.2, cas_only).
  set sarc1' := <[e := ainfo1]> (delete e sarc1).
  iDestruct (ghost_map_lookup with "Hγsa1 e↪ainfo") as %Hsarc1e.
  iMod (ghost_map_delete with "Hγsa1 e↪ainfo") as "Hγsa1".
  iMod (ghost_map_insert e ainfo1 with "Hγsa1") as "[Hγsa1 e↪ainfo1]"; [by apply lookup_delete|].

  iMod ("Hclose" with "[-Hγb AU M⊢Mw' M⊢Ms' e↪ainfo1]") as "_".
  { repeat iExists _. iFrame "HN M●1 Ms●1 Mw●1 Hγsa1 Hγwa1 Hγm1 Hγb1". rewrite omo_insert_r_write_op.
    iNext. repeat iExists _. eapply (dom_same _ _ _ ainfo1) in Hsarc1e as EQdom. rewrite -EQdom.
    iFrame "AllEvents1 AllStrongs1 AllWeaks1 omos↦1 omow↦1 Hγu1 Hγd1 Hγl1 Hγul1 Hnsf1 esf1✓eVsf1 ewf1✓eVwf1".
    iFrame "⊒upds1@Vwf1 ⊒ulcks1@Vwf1 ⊒stf1s@Vsf1 ⊒stf1w@Vwf1 P2". iSplitR; last iSplitL.
    - iApply big_sepL_forall. iIntros "%i %ew %Hew".
      iDestruct (big_sepL_lookup with "AllLocks1") as (eVw zw) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
      iExists eVw,zw. iFrame "ew✓eVw". iPureIntro. split; [done|]. intros. apply COND in H. clear eVEV. des; [by left|].
      right. destruct (decide (e0 = e)) as [->|NEQ].
      + rewrite Hsarc1e in H. inversion H. subst ainfo0. exists e,ainfo1. rewrite lookup_insert. split; [done|]. set_solver +H0.
      + exists e0,ainfo0. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
    - iApply (append_only_type_condition_update with "Hty1"); try done.
    - rewrite EQdom. eapply (sarc_update_1 _ _ _ ainfo1) in Hsarc1e as H; try done; [|solve_lat].
      eapply (sarc_update_2 _ _ _ ainfo1 _ _ _ _ lcks1 lcks1) in Hsarc1e as H0; try done. clear eVEV. des. iPureIntro. split_and!; try done.
      rewrite H0. replace ((Vbs1 ⊔ V1) ⊔ Vbw1) with ((Vbs1 ⊔ Vbw1) ⊔ V1) by solve_lat. clear -LeVbs1Vbw1. solve_lat. }

  iModIntro. wp_pures. wp_bind (casʳˡˣ(_,_,_))%E.

  (* Inv access 2 *)
  iInv "AInv" as "H" "Hclose".
  iDestruct "H" as (?? γs2 ???????) "(%&%&%& %sarc2 & %warc2 & %qsa2 & %qwa2 & %alive2 & %E2 & %Es2 & %Ew2 & %omo2 & %omos2 &
    %omow2 & %stlist2 & %mos2 & %mow2 & %Mono2 & >HN' & >M●2 & >Ms●2 & >Mw●2 & >Hγsa2 & >Hγwa2 & >Hγb2 & >Hγm2 & Alive2)".
  gname_agree with "HN HN'". iClear "HN'".
  iDestruct (ghost_var_agree with "Hγb Hγb2") as %<-.

  iDestruct "Alive2" as (Vbs2 Vbw2 ty2 uf2 stf2 esf2 ewf2 eVsf2 eVwf2 nsf2) "(%zwf2 & %Vsf2 & %Vwf2 & %Vp2 & %qsa2a & %qsa2b & %qu2 & %qd2 & %upds2 &
    %dgds2 & %lcks2 & %ulcks2 & >#AllEvents2 & >#AllStrongs2 & >#AllWeaks2 & >omos↦2 & >omow↦2 & >Hγu2 & >Hγd2 & >Hγl2 & >Hγul2 &
    >#AllLocks2 & [>#⊒upds2@Vwf2 >#⊒ulcks2@Vwf2] & >#esf2✓eVsf2 & >#ewf2✓eVwf2 & Hnsf2 & P2 & Hty2 & >#⊒stf2s@Vsf2 & >#⊒stf2w@Vwf2 & >Pures)".
  iDestruct "Pures" as %(Subuf2 & LASTesf2 & LASTewf2 & eVsf2EV & eVwf2EV & Hqsa2 & Hqwa2 & VALsarc2 & VALwarc2 & VALsarcwarc2 & SeenClone2 &
    SeenWeakClone2 & HInitWrite2 & LASTstf2 & DOMsarc2 & DOMwarc2 & EQqsa2 & Alive2 & VALeid2 & LeVbs2Vbw2 & GeVsf2 & GeVwf2 &
    SeenUpgrade2 & SeenDowngrade2 & SeenUnlock2 & LEsarc2 & LEwarc2 & VALstlist2 & LeVsf2 & EQnsf2).
  iDestruct (OmoAuth_wf with "M●2") as %[OMO_GOOD2 _]. iDestruct (OmoAuth_omo_nonempty with "M●2") as %Nomo2.
  have NZomo2 : length omo2 ≠ 0 by destruct omo2.
  iDestruct (OmoAuth_wf with "Ms●2") as %[OMO_GOODs2 _]. iDestruct (OmoAuth_omo_nonempty with "Ms●2") as %Nomos2.
  have NZomos2 : length omos2 ≠ 0 by destruct omos2.
  iDestruct (OmoSnapOmo_get with "Ms●2") as "#Ms◯2". iDestruct (OmoAuth_OmoEview with "M●2 ⊒M") as %VALM.
  apply omo_stlist_length in OMO_GOODs2 as EQlenMOs2.
  iDestruct (ghost_map_lookup with "Hγsa2 e↪ainfo1") as %Hsarc2e.
  apply elem_of_dom_2 in Hsarc2e as eIN.

  (* The below is necessary for asserting [AllStrongsInner] for new strong message *)
  iDestruct (OmoAuth_OmoEinfo with "M●2 e✓eV") as %HeV.
  iDestruct (OmoAuth_OmoEinfo' with "M●2 e✓eV") as %[eidx Heidx].
  iAssert (∃ es, OmoCW γg γes e es ∗ OmoHb γg γes e es ∗ CWMonoValid γm e)%I with "[]" as (es) "(#e↦es & _ & #MONO✓e)".
  { iDestruct (big_sepL_lookup with "AllEvents2") as "Inner"; [exact HeV|]. des; rewrite eVEV; done. }
  iDestruct (OmoAuth_OmoCW_r' with "Ms●2 e↦es") as %[eidxs Heidxs].
  iDestruct (OmoLe_get _ _ _ _ _ _ eidxs (wr_event (length omos2 - 1)) with "Ms●2") as "#es≤esf2"; [done|..].
  { rewrite last_lookup -lookup_omo_wr_event -omo_write_op_length in LASTesf2.
    replace (Init.Nat.pred (length omos2)) with (length omos2 - 1) in LASTesf2 by lia. done. }
  { simpl. apply lookup_omo_lt_Some in Heidxs. lia. }
  iDestruct (big_sepL_lookup with "AllStrongs2") as (ef2 stf2' eVsf2')
    "(ef2↦esf2 & _ & ef2↪stf2' & _ & MONO✓ef2 & _)"; [rewrite last_lookup in LASTesf2;exact LASTesf2|]. clear eVsf2'.
  iDestruct (CWMono_acc with "Hγm2 MONO✓e MONO✓ef2 e↦es ef2↦esf2 es≤esf2") as "#e≤ef2".
  iDestruct (OmoAuth_OmoCW_l' with "M●2 ef2↦esf2") as %[eidxf2 Heidxf2].
  iDestruct (OmoLe_Le with "M●2 e≤ef2") as %LEeef2; [done|done|].
  iDestruct (OmoAuth_OmoSnap with "M●2 ef2↪stf2'") as %Hstf2'; [done|].
  specialize (strong_arc_persist _ _ _ _ _ _ _ _ OMO_GOOD2 Heidx HeV eVEV eIN VALsarcwarc2 _ _ Hstf2' LEeef2) as eINstf2'.
  iMod (rel_objectively_intro (⊒∅) tid with "[]") as "#⊒∅"; [iApply objective_objectively; iApply monPred_in_bot|].

  wp_apply (append_only_loc_cas_only_cas with "[$Ms●2 $⊒Ms' $omos↦2 $⊒V1]"); try done; [solve_ndisj|].
  iIntros (b2 es2 gens2 vs2 Vs2 V2 mos2' omos2' eVs2 eVsn2)
    "(Pures & #MAXes2 & #es2✓eVs2 & #esn2✓eVsn2 & Ms●2 & #⊒V2 & #⊒Ms2@V2 & omos↦2 & CASE)".
  iDestruct "Pures" as %(Eqgens2 & eVs2EV & LeV1V2).
  iDestruct "CASE" as "[(Pures & _ & #es2=esn2 & RCOMMIT) | [Pures sVs2]]".
  { (* CAS failed, retry *)
    iDestruct "Pures" as %(-> & NEQvs2 & -> & -> & eVsn2EV & eVsn2SYNC).

    set ainfo2 := (ainfo1.1.1.1.1, ainfo1.1.1.1.2 ⊔ V2, ainfo1.1.1.2, ainfo1.1.2, cas_only).
    set sarc2' := <[e := ainfo2]> (delete e sarc2).
    iMod (ghost_map_delete with "Hγsa2 e↪ainfo1") as "Hγsa2".
    iMod (ghost_map_insert e ainfo2 with "Hγsa2") as "[Hγsa2 e↪ainfo2]"; [by apply lookup_delete|].

    iMod ("Hclose" with "[-Hγb AU M⊢Mw' M⊢Ms' e↪ainfo2]") as "_".
    { repeat iExists _. iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγm2 Hγb2". rewrite omo_insert_r_write_op.
      iNext. repeat iExists _. eapply (dom_same _ _ _ ainfo2) in Hsarc2e as EQdom. rewrite -EQdom.
      iFrame "AllEvents2 AllStrongs2 AllWeaks2 omos↦2 omow↦2 Hγu2 Hγd2 Hγl2 Hγul2 Hnsf2 esf2✓eVsf2 ewf2✓eVwf2".
      iFrame "⊒upds2@Vwf2 ⊒ulcks2@Vwf2 ⊒stf2s@Vsf2 ⊒stf2w@Vwf2 P2". iSplitR; last iSplitL.
      - iApply big_sepL_forall. iIntros "%i %ew %Hew".
        iDestruct (big_sepL_lookup with "AllLocks2") as (eVw zw) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
        iExists eVw,zw. iFrame "ew✓eVw". iPureIntro. split; [done|]. intros. apply COND in H. clear eVEV. des; [by left|].
        right. destruct (decide (e0 = e)) as [->|NEQ].
        + rewrite Hsarc2e in H. inversion H. subst ainfo0. exists e,ainfo2. rewrite lookup_insert. split; [done|]. set_solver +H0.
        + exists e0,ainfo0. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
      - iApply (append_only_type_condition_update with "Hty2"); try done.
      - rewrite EQdom. eapply (sarc_update_1 _ _ _ ainfo2) in Hsarc2e as H; try done; [|solve_lat].
        eapply (sarc_update_2 _ _ _ ainfo2 _ _ _ _ lcks2 lcks2) in Hsarc2e as H0; try done. clear eVEV. des. iPureIntro. split_and!; try done.
        rewrite H0. replace ((Vbs2 ⊔ V2) ⊔ Vbw2) with ((Vbs2 ⊔ Vbw2) ⊔ V2) by solve_lat. clear -LeVbs2Vbw2. solve_lat. }

    iModIntro. wp_if. iApply ("IH" $! ainfo2 with "[] [] [] Hγb e↪ainfo2 AU []"); try done.
    replace ainfo2.1.1.1.2 with V2 by solve_lat. iFrame "⊒V2". }

  (* CAS success, commit [Clone e] event *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "sVs2" as (Vm2) "((%Hmos2' & -> & %eVsn2EV & %eVsn2SYNC & %LeVs2Vm2 & %NEqVs2Vm2 & %NLeV2Vs2 & %NEqV1V2 & %LeV2Vm2) &
    #⊒Ms2@Vm2 & #⊒Vm2 & WCOMMIT)".
  replace (length omos2 - 1) with (Init.Nat.pred (length omos2)) in Eqgens2 by lia.
  rewrite omo_write_op_length -last_lookup LASTesf2 in Eqgens2. inversion Eqgens2. subst es2. clear Eqgens2.
  iDestruct (OmoEinfo_agree with "esf2✓eVsf2 es2✓eVs2") as %<-. rewrite eVsf2EV in eVs2EV. inversion eVs2EV. subst nsf2 Vs2.
  have NZSZstf2 : size stf2.1.1.1 ≠ 0.
  { unfold not. intros ZSZstf2. apply size_empty_inv in ZSZstf2. fold_leibniz. rewrite ZSZstf2 dom_empty_iff_L in DOMsarc2.
    rewrite DOMsarc2 in Hsarc2e. done. }
  have EQsz : size stf2.1.1.1 = S (size stf2.1.1.1 - 1) by lia. rewrite {1}EQsz. clear EQsz.

  have LeV0V2 : V0 ⊑ V2 by solve_lat.
  set opId := length E2.
  set M2 : eView := {[opId]} ∪ M.
  set eVop := mkOmoEvent (Clone e) V2 M2.
  set E2' := E2 ++ [eVop].
  set nstf2 : arc_state := ((stf2.1.1.1 ∪ {[opId]}, stf2.1.1.2, stf2.1.2), stf2.2).
  have LeVp2ainfo1 : Vp2 ⊑ ainfo1.1.1.1.2 by eapply LEsarc2.

  iMod "AU" as (????) "[>M●2' [_ Commit]]".
  iDestruct (OmoAuth_agree with "M●2 M●2'") as %(<- & <- & <- & <-).
  iCombine "M●2 M●2'" as "M●2".
  iDestruct (view_at_mono_2 _ V2 with "⊒M@V0''") as "⊒M@V2"; [solve_lat|].
  iMod (OmoAuth_insert_last with "M●2 ⊒M@V2 WCOMMIT []") as "(M●2 & #⊒M2@V2 & #opId↦esn2 & #opId✓eVop & #opId↪nstf2 & WCOMMIT)".
  { have ? : step opId eVop stf2 nstf2; [|iPureIntro; split_and!; try done].
    eapply arc_step_Clone; try done; [set_solver-|by apply elem_of_dom_2 in Hsarc2e; rewrite DOMsarc2 in Hsarc2e|].
    unfold not. intros. rewrite -DOMsarc2 in H. apply VALsarc2 in H. lia. }
  iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ (length Es2) ({[length Es2]} ∪ Ms') with "M●2 [] opId✓eVop") as "[M●2 #opId⊒esn2]".
  { set_solver-. } { iFrame "⊒Ms2@V2". }
  iDestruct (OmoHbToken_finish with "M●2") as "[M●2 M●2']".

  iDestruct "Hnsf2" as "(P1@Vp2 & RES@Vsf2 & #He0 & e0↪ainfo & Hγb0 & Hγul0 & ->)".
  iDestruct (ghost_map_lookup with "Hγwa2 e0↪ainfo") as %Hwarc2e0.
  have EQqsa2a : (qsa2a/2 + qsa2a/2 = qsa2a)%Qp by rewrite -{3}(Qp.mul_div_r qsa2a 2%Qp) -Qp.add_diag.
  replace (qsa2/2 + qwa2/2)%Qp with (((qsa2a/2 + qsa2b)/2 + qwa2/2) + qsa2a/2/2)%Qp; last first.
  { rewrite EQqsa2 -{3}EQqsa2a !Qp.div_add_distr -(Qp.add_assoc (qsa2a/2/2 + qsa2a/2/2)%Qp) -(Qp.add_assoc _ (qsa2a/2/2)%Qp).
    rewrite (Qp.add_comm (qsa2a/2/2)%Qp (qsa2b/2 + qwa2/2)%Qp) !(Qp.add_assoc (qsa2a/2/2)%Qp). done. }
  iDestruct "P1@Vp2" as "[P1@Vp2 P1@Vp2']". iDestruct "Hγb2" as "[Hγb2 Hγb']".

  set ainfo2 := (ainfo1.1.1.1.1, ainfo1.1.1.1.2 ⊔ V2, ainfo1.1.1.2 ∪ {[opId]}, ainfo1.1.2, cas_only).
  set ainfo2' := ((qsa2a/2)%Qp, ainfo2.1.1.1.2, ainfo2.1.1.2, ainfo2.1.2, cas_only).
  set sarc2' := <[opId := ainfo2']> (<[e := ainfo2]> (delete e sarc2)).
  iMod (ghost_map_delete with "Hγsa2 e↪ainfo1") as "Hγsa2".
  iMod (ghost_map_insert e ainfo2 with "Hγsa2") as "[Hγsa2 e↪ainfo2]"; [by apply lookup_delete|].
  iMod (ghost_map_insert opId ainfo2' with "Hγsa2") as "[Hγsa2 opId↪ainfo2']".
  { eapply (dom_same _ _ _ ainfo2) in Hsarc2e. rewrite -not_elem_of_dom -Hsarc2e. unfold not. intros. apply VALsarc2 in H. lia. }

  have LeVp2V2 : Vp2 ⊑ V2 by clear -LeVp2ainfo1 LeV0'V0'' LeV0''V1 LeV1V2; solve_lat.
  iMod ("Commit" $! V2 nstf2 M2 (qsa2a/2)%Qp with "[$⊒V2 $M●2' $WCOMMIT e↪ainfo2 opId↪ainfo2' Hγb Hγb' $P1@Vp2']") as "HΦ".
  { iSplitL; [|iPureIntro; split_and!; try done; set_solver-]. iSplitL "e↪ainfo2 Hγb".
    - repeat iExists _. iFrame "HN AInv ⊒M2@V2 ⊒Mw@V0'' ⊒Ms@V0'' e✓eV e↪ainfo2 Hγb". iSplit.
      + iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. clear -LeV0'V0'' LeV0''V1 LeV1V2. solve_lat.
      + iPureIntro. split_and!; try done; [set_solver +eM|set_solver +SubainfoM].
    - repeat iExists _. iFrame "HN AInv ⊒M2@V2 ⊒Mw@V0'' ⊒Ms@V0'' opId✓eVop opId↪ainfo2' Hγb'". iSplit.
      + iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. clear -LeV0'V0'' LeV0''V1 LeV1V2. solve_lat.
      + iPureIntro. split_and!; try done; [set_solver-|by right;left;eexists|set_solver +SubainfoM]. }

  iMod (CWMono_insert_last_last (wr_event (length omo2)) with "Hγm2 M●2 Ms●2 opId↦esn2")
    as "(Hγm2 & #MONO✓opId & M●2 & Ms●2)".
  { by rewrite lookup_omo_wr_event omo_append_w_write_op omo_write_op_length lookup_app_1_eq. }
  { by rewrite omo_append_w_length /= Nat.add_sub. }

  iAssert (AllStrongsInner γg γes γs2 γss γm (length (omo_write_op omos2)) (length Es2))%I with "[-]" as "#NewStrongInner".
  { iExists opId,nstf2,eVsn2. subst nstf2. rewrite eVsn2EV -H0 size_union; last first.
    { have NIN : opId ∉ stf2.1.1.1; [|set_solver +NIN]. unfold not. intros. rewrite -DOMsarc2 in H. apply VALsarc2 in H. lia. }
    have EQsz : size stf2.1.1.1 = size st1.1.1.1 by lia. rewrite EQsz size_singleton.
    replace (Z.of_nat (size st1.1.1.1) + 1)%Z with (Z.of_nat (size st1.1.1.1 + 1)) by lia.
    iFrame "opId↦esn2 opId⊒esn2 opId↪nstf2 esn2✓eVsn2 MONO✓opId". iSplit; [done|].
    rewrite -{1}omo_write_op_length. replace (length omos2) with (S (length omos2 - 1)) by lia.
    iDestruct (big_sepL_lookup with "AllStrongs2") as (ef2' stf2'' eVsf2')
      "(ef2'↦esf2 & _ & ef2'↪stf2'' & esf2✓eVsf2' & _ & %eVsf2'EV & _)"; [rewrite last_lookup in LASTesf2;exact LASTesf2|].
    iDestruct (OmoCW_agree_2 with "ef2↦esf2 ef2'↦esf2") as %[_ <-].
    iDestruct (OmoSnap_agree with "ef2↪stf2' ef2'↪stf2''") as %<-.
    iDestruct (OmoEinfo_agree with "esf2✓eVsf2 esf2✓eVsf2'") as %<-.
    rewrite eVsf2EV /= in eVsf2'EV. inversion eVsf2'EV.
    have EQsz' : size stf2.1.1.1 = size stf2'.1.1.1 by lia. clear H1.

    iDestruct (OmoAuth_OmoCW_l with "M●2 ef2↦esf2") as %[eVf2 HeVf2].
    iDestruct (OmoEinfo_get with "M●2") as "#ef2✓eVf2"; [exact HeVf2|].
    iAssert (⌜ opId ≠ ef2 ⌝)%I with "[-]" as %NEQef2.
    { iIntros "%EQef2". subst ef2. iDestruct (OmoCW_agree_1 with "opId↦esn2 ef2↦esf2") as %[_ <-].
      rewrite last_lookup -lookup_omo_wr_event in LASTesf2. eapply lookup_omo_event_valid in LASTesf2; [|done].
      rewrite lookup_lt_is_Some in LASTesf2. lia. }
    iDestruct (OmoLt_get_append_w with "M●2 ef2✓eVf2") as "#ef2<opId"; [done|].

    iExists omos2,ef2,esf2,eVop,eVsf2,stf2'. iFrame "Ms◯2 ef2↦esf2 opId✓eVop esf2✓eVsf2 ef2↪stf2' ef2<opId". iPureIntro.
    replace (length (omo_write_op omos2) - 1) with (Init.Nat.pred (length (omo_write_op omos2))) by lia.
    rewrite -last_lookup -EQsz eVsf2EV /=. split_and!; try done; [lia|]. left. split; [lia|]. left. exists e. done. }

  iDestruct (AllEvents_after_strong_write_event with "AllEvents2 M●2 opId↦esn2 opId⊒esn2 MONO✓opId") as "#AllEvents2'"; [done|done|].
  have NEQe : e ≠ opId by unfold not; intros; subst e; apply VALsarc2 in eIN; lia.

  iMod ("Hclose" with "[-HΦ]") as "_".
  { repeat iExists _. iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγm2 Hγb2". rewrite omo_append_w_write_op.
    iNext. do 4 iExists _. iExists nstf2,_,_,_,_,(size st1.1.1.1 + 1),_. iExists Vm2,Vwf2,Vp2. repeat iExists _.
    iFrame "AllEvents2' AllWeaks2 omos↦2 omow↦2 Hγu2 Hγd2 Hγl2 Hγul2 ⊒upds2@Vwf2 ⊒ulcks2@Vwf2 esn2✓eVsn2 ewf2✓eVwf2".
    have EQ : size st1.1.1.1 + 1 = S (size st1.1.1.1) by lia. rewrite {1}EQ. clear EQ.
    iFrame "P1@Vp2 RES@Vsf2 He0 e0↪ainfo Hγb0 Hγul0 P2 ⊒stf2s@Vsf2 ⊒stf2w@Vwf2".
    iSplitR; last iSplitR; last iSplitR; last iSplitL; try done.
    - iApply big_sepL_snoc. iFrame "AllStrongs2 NewStrongInner".
    - iApply big_sepL_forall. iIntros "%i %ew %Hew".
      iDestruct (big_sepL_lookup with "AllLocks2") as (eVw zw) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
      iExists eVw,zw. iFrame "ew✓eVw". iPureIntro. split; [done|]. intros. apply COND in H. clear eVEV. des; [by left|].
      right. destruct (decide (e0 = e)) as [->|NEQ].
      + rewrite Hsarc2e in H. inversion H. subst ainfo0.
        exists e,ainfo2. rewrite lookup_insert_ne; [by rewrite lookup_insert|done].
      + exists e0,ainfo0. rewrite lookup_insert_ne.
        * rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
        * unfold not. intros. subst e0. apply elem_of_dom_2 in H. apply VALsarc2 in H. lia.
    - destruct ty2.
      + iDestruct "Hty2" as "[[H|[(%e' & %ainfo' & %Hsarc2e' & %ewf2IN)|%ZSZ]] H']"; iFrame "H'"; [iLeft; iFrame "H"|..|lia].
        iRight. iLeft. destruct (decide (e' = e)) as [->|NEQ].
        * rewrite Hsarc2e in Hsarc2e'. inversion Hsarc2e'. subst ainfo'. iExists e,ainfo2. iPureIntro.
          rewrite lookup_insert_ne; [by rewrite lookup_insert|done].
        * iExists e',ainfo'. iPureIntro. rewrite lookup_insert_ne.
          -- rewrite lookup_insert_ne; [|done]. by rewrite lookup_delete_ne.
          -- unfold not. intros. subst e'. apply elem_of_dom_2 in Hsarc2e'. apply VALsarc2 in Hsarc2e'. lia.
      + iDestruct "Hty2" as %(H1 & H2 & H3 & H4). iPureIntro. split_and!; try done. clear eVEV. des. destruct (decide (e0 = e)) as [->|NEQ].
        * rewrite Hsarc2e in H5. inversion H5. subst ainfo0. done.
        * exists e0,ainfo0. split_and!; try done; [set_solver +H3|]. rewrite lookup_insert_ne.
          -- rewrite lookup_insert_ne; [|done]. by rewrite lookup_delete_ne.
          -- unfold not. intros. subst e0. apply elem_of_dom_2, VALsarc2 in H5. lia.
    - iPureIntro. eapply (sarc_update_1 _ _ _ ainfo2) in Hsarc2e as H; try done; [|solve_lat|set_solver-].
      eapply (sarc_update_2 _ _ _ ainfo2 _ _ _ _ lcks2 lcks2) in Hsarc2e as H1; try done; [|set_solver-].
      rewrite !last_snoc eVsn2EV /= size_union; last first.
      { have FRESH : opId ∉ stf2.1.1.1; [|set_solver +FRESH].
        unfold not. intros. rewrite -DOMsarc2 in H2. apply VALsarc2 in H2. lia. }
      rewrite size_singleton. replace (Z.of_nat (size st1.1.1.1) + 1)%Z with (Z.of_nat (size st1.1.1.1 + 1)) by lia.
      eapply (dom_same _ _ _ ainfo2) in Hsarc2e as EQdom. clear eVEV. des. split_and!; try done.
      + rewrite map_fold_insert_L; [|by apply frac_sum_wf|]; last first.
        { rewrite -not_elem_of_dom -EQdom. unfold not. intros. apply VALsarc2 in H9. lia. }
        by rewrite {1}/frac_sum /= -map_fold_init_frac_op Qp.add_assoc EQqsa2a -EQqsa2.
      + rewrite dom_insert_L /ArcsValid. intros. rewrite app_length /=.
        have [e0EQ|e0IN] : e0 = opId ∨ e0 ∈ dom (<[e := ainfo2]> (delete e sarc2)); [set_solver +H9|subst e0; lia|apply H5 in e0IN; lia].
      + unfold ArcsValid. intros. rewrite app_length /=. apply VALwarc2 in H9. lia.
      + rewrite dom_insert_L -EQdom /ArcsValid2. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H9. inversion H9. subst eV0. done.
        * rewrite lookup_app_1_ne in H9; [|done]. apply VALsarcwarc2 in H9 as H10. destruct (eV0.(type)) eqn:HeV0; try done;
          unfold not; intros; (have [e2EQ|e2IN] : e2 = opId ∨ e2 ∈ dom sarc2; [set_solver +H11|..|done]); subst e2;
          apply VALeid2 in H9; rewrite HeV0 in H9; lia.
      + unfold SeenClone. intros. destruct (decide (e' = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H10. inversion H10. subst eV0. inversion H11. subst e0.
          rewrite lookup_insert_ne in H9; [|done]. rewrite lookup_insert in H9. inversion H9. subst ainfo0. set_solver-.
        * rewrite lookup_app_1_ne in H10; [|done]. destruct (decide (e0 = opId)) as [->|NEQ'].
          { apply VALeid2 in H10. rewrite H11 in H10. lia. }
          rewrite lookup_insert_ne in H9; [|done]. destruct (decide (e0 = e)) as [->|NEQ''].
          -- rewrite lookup_insert in H9. inversion H9. subst ainfo0.
             specialize (SeenClone2 _ _ _ _ Hsarc2e H10 H11). set_solver +SeenClone2.
          -- rewrite lookup_insert_ne in H9; [|done]. rewrite lookup_delete_ne in H9; [|done]. eapply SeenClone2; try done.
      + unfold SeenWeakClone. intros. destruct (decide (e' = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H10. inversion H10. subst eV0. done.
        * rewrite lookup_app_1_ne in H10; [|done]. eapply SeenWeakClone2; try done.
      + rewrite omo_append_w_write_op lookup_app_l; [done|]. rewrite -omo_write_op_length. lia.
      + rewrite dom_insert_L -EQdom DOMsarc2. set_solver-.
      + by rewrite /ArcAlive Forall_app Forall_singleton.
      + eapply EventIdValid_update; try done. simpl. apply lookup_lt_Some in HeV. done.
      + rewrite map_fold_insert_L; [rewrite H1 {1}/view_join_total|solve_lat|]; last first.
        { rewrite -not_elem_of_dom -EQdom. unfold not. intros. apply VALsarc2 in H9. lia. }
        replace ((Vbs2 ⊔ V2) ⊔ Vbw2) with ((Vbs2 ⊔ Vbw2) ⊔ V2) by solve_lat.
        have Leainfo2'V2 : ainfo2'.1.1.1.2 ⊑ V2.
        { subst ainfo2' ainfo2 ainfo1. simpl in *. clear -LeV0'V0'' LeV0''V1 LeV1V2. solve_lat. }
        have Temp : ∀ (V1 V2 V3 V4 V5 V6 : view), V1 ⊑ V3 → (((V1 ⊔ (V2 ⊔ V3)) ⊔ V4) ⊔ V5) ⊔ V6 = ((V2 ⊔ V4) ⊔ V5 ⊔ V6) ⊔ V3 by solve_lat.
        rewrite Temp; [|done]. clear -LeVbs2Vbw2 LeVs2Vm2. solve_lat.
      + solve_lat.
      + unfold SeenUpgrade. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H9. inversion H9. subst eV0. done.
        * rewrite lookup_app_1_ne in H9; [|done]. by eapply SeenUpgrade2.
      + unfold SeenDowngrade. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H9. inversion H9. subst eV0. done.
        * rewrite lookup_app_1_ne in H9; [|done]. apply SeenDowngrade2 in H9. destruct (eV0.(type)); try done. des; [by left|].
          right. have NEQ' : e' ≠ opId by unfold not; intros; subst e'; apply elem_of_dom_2, VALsarc2 in H9; lia.
          destruct (decide (e' = e)) as [->|NEQ''].
          -- rewrite Hsarc2e in H9. inversion H9. subst ainfo0. exists e,ainfo2. split; [|set_solver +H10].
             rewrite lookup_insert_ne; [|done]. rewrite lookup_insert. done.
          -- exists e',ainfo0. do 2 (rewrite lookup_insert_ne; [|done]). rewrite lookup_delete_ne; [|done]. done.
      + unfold SeenUnlock. intros. apply SeenUnlock2 in H9. des; [by left|]. right.
        have NEQ : e' ≠ opId by unfold not; intros; subst e'; apply elem_of_dom_2, VALsarc2 in H9; lia.
        destruct (decide (e' = e)) as [->|NEQ'].
        * rewrite Hsarc2e in H9. inversion H9. subst ainfo0. exists e,ainfo2. split; [|set_solver +H10].
          rewrite lookup_insert_ne; [|done]. by rewrite lookup_insert.
        * exists e',ainfo0. do 2 (rewrite lookup_insert_ne; [|done]). rewrite lookup_delete_ne; [|done]. done.
      + unfold ArcsSeen. intros. destruct (decide (e0 = opId)) as [->|NEQ]; last destruct (decide (e0 = e)) as [->|NEQ'].
        * rewrite lookup_insert in H9. inversion H9. subst ainfo0. solve_lat.
        * rewrite lookup_insert_ne in H9; [|done]. rewrite lookup_insert in H9. inversion H9. solve_lat.
        * do 2 (rewrite lookup_insert_ne in H9; [|done]). rewrite lookup_delete_ne in H9; [|done]. eapply LEsarc2. done.
      + rewrite /StlistValid Forall_app Forall_singleton. split; [done|]. intros. subst nstf2. simpl in *.
        apply elem_of_dom_2 in Hwarc2e0. rewrite DOMwarc2 in Hwarc2e0. done.
      + rewrite decide_False; [done|]. lia.
      + lia. }

  iModIntro. wp_pures. by iApply "HΦ".
Qed.

Lemma clone_weak_spec :
  clone_weak_spec' code.clone_weak ArcInv WeakArc.
Proof.
  intros N DISJ l tid γg M e V0 P1 P2. iIntros "#⊒V0 WArc" (Φ) "AU".
  iDestruct "WArc" as (??????????) "(%&%&%&%&%&%&%& #HN & #AInv & #⊒M & #⊒Ms & #⊒Mw & #e✓eV & #⊒ainfo & Hγb & e↪ainfo & Hγul & HeP2 &
    (%Hainfo2 & %eM & %eVEV & %SubainfoM & %SubainfoMw))".
  iLöb as "IH" forall (ainfo Hainfo2 SubainfoM SubainfoMw) "⊒ainfo".
  wp_lam. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (!ʳˡˣ _)%E.

  (* Inv access 1 *)
  iInv "AInv" as "H" "Hclose".
  iDestruct "H" as (?? γs1 ???????) "(%&%&%& %sarc1 & %warc1 & %qsa1 & %qwa1 & %alive1 & %E1 & %Es1 & %Ew1 & %omo1 & %omos1 &
    %omow1 & %stlist1 & %mos1 & %mow1 & %Mono1 & >HN' & >M●1 & >Ms●1 & >Mw●1 & >Hγsa1 & >Hγwa1 & >Hγb1 & >Hγm1 & Alive1)".
  gname_agree with "HN HN'". iClear "HN'".
  iDestruct (ghost_var_agree with "Hγb Hγb1") as %<-.

  iDestruct (OmoEview_update with "M●1 ⊒M ⊒Mw") as (Mw') "(M●1 & #⊒Mw' & M⊢Mw' & %SubMwMw')".
  iDestruct (OmoEview_update with "M●1 ⊒M ⊒Ms") as (Ms') "(M●1 & #⊒Ms' & M⊢Ms' & %SubMsMs')".
  iCombine "⊒V0 ⊒ainfo" as "⊒V0'". rewrite monPred_in_view_op. set V0' := V0 ⊔ ainfo.1.1.1.2.
  iCombine "⊒M ⊒Ms ⊒Mw ⊒ainfo ⊒Mw' ⊒Ms' HeP2" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0'") as (V0'')
    "(#⊒V0'' & %LeV0'V0'' & (#⊒M@V0'' & #⊒Ms@V0'' & #⊒Mw@V0'' & #⊒ainfo@V0'' & #⊒Mw'@V0'' & #⊒Ms'@V0'' & HeP2@V0''))".

  iDestruct "Alive1" as (Vbs1 Vbw1 ty1 uf1 stf1 esf1 ewf1 eVsf1 eVwf1 nsf1) "(%zwf1 & %Vsf1 & %Vwf1 & %Vp1 & %qsa1a & %qsa1b & %qu1 & %qd1 & %upds1 &
    %dgds1 & %lcks1 & %ulcks1 & >#AllEvents1 & >#AllStrongs1 & >#AllWeaks1 & >omos↦1 & >omow↦1 & >Hγu1 & >Hγd1 & >Hγl1 & >Hγul1 &
    >#AllLocks1 & [>#⊒upds1@Vwf1 >#⊒ulcks1@Vwf1] & >#esf1✓eVsf1 & >#ewf1✓eVwf1 & Hnsf1 & P2 & Hty1 & >#⊒stf1s@Vsf1 & >#⊒stf1w@Vwf1 & >Pures)".
  iDestruct "Pures" as %(Subuf1 & LASTesf1 & LASTewf1 & eVsf1EV & eVwf1EV & Hqsa1 & Hqwa1 & VALsarc1 & VALwarc1 & VALsarcwarc1 & SeenClone1 &
    SeenWeakClone1 & HInitWrite1 & LASTstf1 & DOMsarc1 & DOMwarc1 & EQqsa1 & Alive1 & VALeid1 & LeVbs1Vbw1 & GeVsf1 & GeVwf1 &
    SeenUpgrade1 & SeenDowngrade1 & SeenUnlock1 & LEsarc1 & LEwarc1 & VALstlist1 & LeVsf1 & EQnsf1).

  wp_apply (append_only_loc_relaxed_read with "[$Mw●1 $⊒Mw' $omow↦1 $⊒V0'']"); [solve_ndisj|].
  iIntros (ew1 genw1 vw1 Vw1 V1 eVw1 eVwn1) "(Pures & Mw●1 & _ & #MAXew1 & #ew1✓eVw1 & #ewn1✓eVwn1 & _ & #⊒V1 & _ & #⊒Mw1@V1 & omow↦1)".
  iDestruct "Pures" as %(Hgenw1 & eVw1EV & LeV0''V1 & eVwn1EV & eVwn1SYNC).
  iDestruct (big_sepL_lookup with "AllWeaks1") as (eVw1' zw1) "(ew1✓eVw1' & [%eVw1'EV %GEzw1] & Hgenw1)"; [exact Hgenw1|].
  iDestruct (OmoEinfo_agree with "ew1✓eVw1 ew1✓eVw1'") as %<-. rewrite eVw1EV /= in eVw1'EV. subst vw1.

  (* Prove that 1 ≤ zw1 *)
  iDestruct (ghost_var_agree with "Hγul Hγul1") as %<-.
  iDestruct (weak_counter_load_valid with "Mw●1 Hγwa1 [] MAXew1 ew1✓eVw1 ewf1✓eVwf1 e↪ainfo Hnsf1 Hty1") as %GEzw1'.
  { by rewrite omo_insert_r_write_op. } { by rewrite omo_insert_r_write_op. } { by rewrite eVw1EV. } { by rewrite eVwf1EV. } { done. }
  { done. } { done. } { set_solver +SubainfoMw SubMwMw'. } { rewrite omo_insert_r_write_op. iFrame "AllWeaks1". }
  have NEQzw1 : zw1 ≠ (-1)%Z by lia.

  set ainfo1 := (ainfo.1.1.1.1, ainfo.1.1.1.2 ⊔ V1, ainfo.1.1.2, ainfo.1.2, cas_only).
  set warc1' := <[e := ainfo1]> (delete e warc1).
  iDestruct (ghost_map_lookup with "Hγwa1 e↪ainfo") as %Hwarc1e.
  iMod (ghost_map_delete with "Hγwa1 e↪ainfo") as "Hγwa1".
  iMod (ghost_map_insert e ainfo1 with "Hγwa1") as "[Hγwa1 e↪ainfo1]"; [by apply lookup_delete|].

  iMod ("Hclose" with "[-AU Hγb e↪ainfo1 M⊢Mw' M⊢Ms' Hγul HeP2@V0'']") as "_".
  { repeat iExists _. iFrame "HN M●1 Ms●1 Mw●1 Hγb1 Hγsa1 Hγwa1 Hγm1". rewrite omo_insert_r_write_op.
    iNext. repeat iExists _. apply (dom_same _ _ _ ainfo1) in Hwarc1e as EQdom. rewrite -EQdom.
    iFrame "AllEvents1 AllStrongs1 AllWeaks1 omos↦1 omow↦1 Hγu1 Hγd1 Hγl1 Hγul1 AllLocks1 Hnsf1 Hty1".
    iFrame "esf1✓eVsf1 ewf1✓eVwf1 ⊒upds1@Vwf1 ⊒ulcks1@Vwf1 ⊒stf1s@Vsf1 ⊒stf1w@Vwf1". iSplitL.
    - destruct (decide (e = 0)) as [->|NEQ]; [by rewrite Hwarc1e lookup_insert|].
      rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
    - iPureIntro. eapply (warc_update_1 _ _ _ ainfo1) in Hwarc1e as H; try done; [|solve_lat].
      eapply (warc_update_2 _ _ _ ainfo1) in Hwarc1e as H0; try done. clear eVEV. des. split_and!; try done.
      + rewrite H0. replace (Vbs1 ⊔ (Vbw1 ⊔ V1)) with ((Vbs1 ⊔ Vbw1) ⊔ V1) by solve_lat. clear -LeVbs1Vbw1. solve_lat.
      + rewrite H0. destruct (decide (nsf1 = 0)); [|done]. solve_lat. }

  iModIntro. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (casʳˡˣ(_,_,_))%E.

  (* Inv access 2 *)
  iInv "AInv" as "H" "Hclose".
  iDestruct "H" as (?? γs2 ???????) "(%&%&%& %sarc2 & %warc2 & %qsa2 & %qwa2 & %alive2 & %E2 & %Es2 & %Ew2 & %omo2 & %omos2 &
    %omow2 & %stlist2 & %mos2 & %mow2 & %Mono2 & >HN' & >M●2 & >Ms●2 & >Mw●2 & >Hγsa2 & >Hγwa2 & >Hγb2 & >Hγm2 & Alive2)".
  gname_agree with "HN HN'". iClear "HN'".
  iDestruct (ghost_var_agree with "Hγb Hγb2") as %<-.
  iDestruct (OmoAuth_omo_nonempty with "M●2") as %Nomo2.
  have NZomo2 : length omo2 ≠ 0 by destruct omo2.
  iDestruct (OmoSnapOmo_get with "Mw●2") as "#Mw◯2".

  iDestruct "Alive2" as (Vbs2 Vbw2 ty2 uf2 stf2 esf2 ewf2 eVsf2 eVwf2 nsf2) "(%zwf2 & %Vsf2 & %Vwf2 & %Vp2 & %qsa2a & %qsa2b & %qu2 & %qd2 & %upds2 &
    %dgds2 & %lcks2 & %ulcks2 & >#AllEvents2 & >#AllStrongs2 & >#AllWeaks2 & >omos↦2 & >omow↦2 & >Hγu2 & >Hγd2 & >Hγl2 & >Hγul2 &
    >#AllLocks2 & [>#⊒upds2@Vwf2 >#⊒ulcks2@Vwf2] & >#esf2✓eVsf2 & >#ewf2✓eVwf2 & Hnsf2 & P2 & Hty2 & >#⊒stf2s@Vsf2 & >#⊒stf2w@Vwf2 & >Pures)".
  iDestruct "Pures" as %(Subuf2 & LASTesf2 & LASTewf2 & eVsf2EV & eVwf2EV & Hqsa2 & Hqwa2 & VALsarc2 & VALwarc2 & VALsarcwarc2 & SeenClone2 &
    SeenWeakClone2 & HInitWrite2 & LASTstf2 & DOMsarc2 & DOMwarc2 & EQqsa2 & Alive2 & VALeid2 & LeVbs2Vbw2 & GeVsf2 & GeVwf2 &
    SeenUpgrade2 & SeenDowngrade2 & SeenUnlock2 & LEsarc2 & LEwarc2 & VALstlist2 & LeVsf2 & EQnsf2).
  iMod (rel_objectively_intro (⊒∅) tid with "[]") as "#⊒∅"; [by iApply objective_objectively; iApply monPred_in_bot|].

  wp_apply (append_only_loc_cas_general with "[$Mw●2 $⊒Mw' $omow↦2 $⊒V1]"); try done; [solve_ndisj|..]; [set_solver +NEQzw1 Subuf2|].
  iIntros (b2 ew2 genw2 vw2 Vw2 V2 mow2' omow2' eVw2 eVwn2)
    "(Pures & #MAXew2 & #ew2✓eVw2 & #ewn2✓eVwn2 & Mw●2 & #⊒V2 & #⊒Mw2@V2 & CASE)".
  iDestruct "Pures" as %(Eqgenw2 & eVw2EV & LeV1V2).
  iDestruct "CASE" as "[(Pures & _ & omow↦2 & _) | [Pures sVw2]]".
  { (* CAS failed, try again *)
    iDestruct "Pures" as %(-> & NEQvw2 & -> & -> & eVwn2EV & eVwn2SYNC).

    set ainfo2 := (ainfo1.1.1.1.1, ainfo1.1.1.1.2 ⊔ V2, ainfo1.1.1.2, ainfo1.1.2, cas_only).
    set warc2' := <[e := ainfo2]> (delete e warc2).
    iDestruct (ghost_map_lookup with "Hγwa2 e↪ainfo1") as %Hwarc2e.
    iMod (ghost_map_delete with "Hγwa2 e↪ainfo1") as "Hγwa2".
    iMod (ghost_map_insert e ainfo2 with "Hγwa2") as "[Hγwa2 e↪ainfo2]"; [by apply lookup_delete|].

    iMod ("Hclose" with "[-Hγb e↪ainfo2 AU Hγul HeP2@V0'']") as "_".
    { repeat iExists _. iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγm2 Hγb2". rewrite omo_insert_r_write_op.
      iNext. repeat iExists _. eapply (dom_same _ _ _ ainfo2) in Hwarc2e as EQdom. rewrite -EQdom.
      iFrame "AllEvents2 AllStrongs2 AllWeaks2 omos↦2 omow↦2 Hγu2 Hγd2 Hγl2 Hγul2 AllLocks2 Hnsf2 Hty2".
      iFrame "esf2✓eVsf2 ewf2✓eVwf2 ⊒upds2@Vwf2 ⊒ulcks2@Vwf2 ⊒stf2s@Vsf2 ⊒stf2w@Vwf2". iSplitL.
      - destruct (decide (e = 0)) as [->|NEQ]; [by rewrite lookup_insert|].
        rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
      - iPureIntro. eapply (warc_update_1 _ _ _ ainfo2) in Hwarc2e as H; try done; [|solve_lat].
        eapply (warc_update_2 _ _ _ ainfo2) in Hwarc2e as H0; try done. clear eVEV. des. split_and!; try done.
        + rewrite H0. replace (Vbs2 ⊔ (Vbw2 ⊔ V2)) with ((Vbs2 ⊔ Vbw2) ⊔ V2) by solve_lat. clear -LeVbs2Vbw2. solve_lat.
        + destruct (decide (nsf2 = 0)); [|done]. rewrite H0. clear -LeVsf2. solve_lat. }

    iModIntro. wp_if. replace (ainfo.1.1.1.1/2)%Qp with (ainfo2.1.1.1.1/2)%Qp by done.
    iDestruct (view_at_elim with "⊒V0'' HeP2@V0''") as "HeP2".
    iApply ("IH" with "[] [] [] Hγb e↪ainfo2 Hγul HeP2 AU []"); [done..|].
    subst ainfo2 ainfo1. simpl. replace ((ainfo.1.1.1.2 ⊔ V1) ⊔ V2) with V2; [done|]. solve_lat. }

  (* CAS success, commit [WeakClone] *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "sVw2" as (Vm2) "((%Hmow2' & %Homow2' & %eVwn2EV & %eVwn2SYNC & %LeVw2Vm2 & %NEqVw2Vm2 & %NLeV2Vw2 & %NEqV1V2 & _) &
    _ & omow↦2 & _ & WCOMMIT)".

  rewrite last_lookup -omo_write_op_length in LASTewf2.
  replace (Init.Nat.pred (length omow2)) with (length omow2 - 1) in LASTewf2 by lia.
  rewrite LASTewf2 in Eqgenw2. inversion Eqgenw2. subst ew2.
  iDestruct (OmoEinfo_agree with "ewf2✓eVwf2 ew2✓eVw2") as %<-.
  rewrite eVwf2EV in eVw2EV. inversion eVw2EV. subst zwf2 Vw2.

  destruct ty2; [|by iDestruct "Hty2" as %[? _]].
  iDestruct "Hty2" as "[_ [%Hzw1 ->]]". subst zw1.

  (* Insert [WeakClone] event right after the latest observation in eView *)
  iDestruct (OmoEview_latest_elem with "⊒M") as (e1) "[MAXe1 %e1IN]".
  iDestruct (OmoAuth_OmoEview with "M●2 ⊒M") as %VALM.
  apply VALM in e1IN as He1.
  iDestruct (OmoAuth_wf with "M●2") as %[OMO_GOOD2 _].
  eapply lookup_omo_surjective in He1 as Heidx1; [|done]. destruct Heidx1 as [eidx1 Heidx1].
  eapply omo_stlist_length in OMO_GOOD2 as EQlenST2.
  have [st1 Hst1] : is_Some (stlist2 !! (gen_of eidx1)).
  { by rewrite lookup_lt_is_Some -EQlenST2; apply lookup_omo_lt_Some in Heidx1. }

  iDestruct (OmoAuth_OmoEinfo with "M●2 e✓eV") as %HeV.
  iDestruct (OmoAuth_OmoEinfo' with "M●2 e✓eV") as %[eidx Heidx].
  iDestruct (ghost_map_lookup with "Hγwa2 e↪ainfo1") as %Hwarc2e.
  have [st Hst] : is_Some (stlist2 !! (gen_of eidx)) by rewrite lookup_lt_is_Some -EQlenST2; apply lookup_omo_lt_Some in Heidx.
  have eINdom : e ∈ dom warc2 by apply elem_of_dom_2 in Hwarc2e.
  specialize (weak_arc_persist _ _ _ _ _ _ (dom sarc2) (dom warc2) OMO_GOOD2 Heidx HeV eVEV eINdom VALsarcwarc2) as Hstlist2.

  iDestruct (big_sepS_elem_of _ _ e with "MAXe1") as "e≤e1"; [done|].
  iDestruct (OmoLe_Le with "M●2 e≤e1") as %LEgengen1; [done|done|].
  apply Hstlist2 in Hst1 as eINst1; [|done].

  have LeV0V2 : V0 ⊑ V2 by solve_lat.
  set opId := length E2.
  set M2 : eView := {[opId]} ∪ M.
  set eVop := mkOmoEvent (WeakClone e) V2 M2.
  set E2' := E2 ++ [eVop].
  set gen1 := gen_of eidx1.
  set nst1 := (st1.1, (st1.2.1.1 ∪ {[opId]}, st1.2.1.2, st1.2.2)).

  have STEPop : step opId eVop st1 nst1.
  { eapply arc_step_WeakClone; try done; [set_solver-|]. unfold not. intros.
    specialize (weak_state_valid _ _ _ _ _ OMO_GOOD2 Hst1) as H'. apply H' in H. lia. }
  specialize (weak_arc_insert_gen_good _ _ _ _ _ _ OMO_GOOD2 Hst1 STEPop HInitWrite2 Alive2)
    as (stlist2' & Hgengood2 & Hstlist2').

  iMod "AU" as (????) "[>M●2' [_ Commit]]".
  iDestruct (OmoAuth_agree with "M●2 M●2'") as %(<- & <- & <- & <-). iCombine "M●2 M●2'" as "M●2".
  iDestruct (OmoSnapStates_get with "M●2") as "#ST◯2".
  iDestruct (OmoUB_into_gen with "M●2 MAXe1") as %MAXgen1; [done|].

  iDestruct (view_at_mono_2 _ V2 with "⊒M@V0''") as "⊒M@V2"; [solve_lat|].
  iMod (OmoAuth_insert _ _ _ _ _ _ _ _ _ _ (gen_of eidx1) with "M●2 ⊒M@V2 WCOMMIT []") as (γs2')
    "(M●2 & #⊒M1@V2 & #opId↦ewn2 & #opId✓eVop & WCOMMIT)"; [iPureIntro; split_and!; try done; [by subst eVop|set_solver-]|].
  iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ (length Ew2) ({[length Ew2]} ∪ Mw') with "M●2 [] opId✓eVop") as "[M●2 #opId⊒ewn2]".
  { set_solver-. } { iFrame "⊒Mw2@V2". }

  iMod (SeenPrevStrong_after_weak_event with "M●2 Ms●2 Mw●2 omos↦2 Hγm2 [] M⊢Ms' AllEvents2 AllStrongs2 opId✓eVop opId↦ewn2")
    as "(#SeenPrevStrongopId & [M●2 M●2'] & Ms●2 & Mw●2 & omos↦2 & Hγm2 & M⊢Ms')"; [exact e1IN|done|done|..].
  { iDestruct (view_at_mono_2 _ V2 with "⊒Ms'@V0''") as "⊒Ms'@V2"; [solve_lat|]. iFrame "⊒Ms'@V2". }

  iDestruct (AllStrongs_update with "M●2 Ms●2 Mw●2 omos↦2 AllStrongs2 opId↦ewn2 ST◯2") as "#AllStrongs2'";
    [done|..|done|by apply lookup_omo_lt_Some in Heidx1|]. { intros. eapply Hstlist2' in H; [|done]. rewrite H. done. }

  set ainfo2 := (ainfo1.1.1.1.1, ainfo1.1.1.1.2 ⊔ V2, ainfo1.1.1.2 ∪ {[opId]}, ainfo1.1.2, cas_only).
  set ainfo2' := ((qwa2/2)%Qp, ainfo2.1.1.1.2, ainfo2.1.1.2, ainfo2.1.2, cas_only).
  set warc2' := <[opId := ainfo2']> (<[e := ainfo2]> (delete e warc2)).
  iMod (ghost_map_delete with "Hγwa2 e↪ainfo1") as "Hγwa2".
  iMod (ghost_map_insert e ainfo2 with "Hγwa2") as "[Hγwa2 e↪ainfo2]"; [by apply lookup_delete|].
  iMod (ghost_map_insert opId ainfo2' with "Hγwa2") as "[Hγwa2 opId↪ainfo2]".
  { eapply (dom_same _ _ _ ainfo2) in Hwarc2e. rewrite -not_elem_of_dom -Hwarc2e. unfold not. intros. apply VALwarc2 in H. lia. }
  replace (qsa2/2 + qwa2/2)%Qp with ((qsa2/2 + (qwa2/2/2)) + (qwa2/2/2))%Qp; last first.
  { by rewrite -Qp.add_assoc -Qp.div_add_distr Qp.add_diag Qp.mul_div_r. }
  iDestruct (ghost_var_agree with "Hγul Hγul2") as %<-.
  iDestruct "Hγb2" as "[Hγb2 Hγb']". iDestruct "Hγul2" as "[Hγul2 Hγul']".

  iMod ("Commit" $! V2 _ _ _ M2 with "[$⊒V2 $M●2' $WCOMMIT e↪ainfo2 opId↪ainfo2 Hγb Hγb' Hγul Hγul' HeP2@V0'']") as "HΦ".
  { have LE1 : ainfo.1.1.1.2 ⊑ V1 by solve_lat.
    iSplitL; [iSplitL "e↪ainfo2 Hγb Hγul HeP2@V0''"|].
    - repeat iExists _. iFrame "HN AInv ⊒M1@V2 e↪ainfo2 ⊒Ms@V0'' ⊒Mw@V0'' e✓eV Hγb Hγul HeP2@V0''". iSplit.
      + iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. solve_lat.
      + iPureIntro. split_and!; try done; [set_solver +eM|set_solver +SubainfoM].
    - repeat iExists _. iFrame "HN AInv ⊒M1@V2 opId↪ainfo2 ⊒Ms@V0'' ⊒Mw@V0'' opId✓eVop Hγb' Hγul'". iSplit; last iSplit.
      + iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. solve_lat.
      + iClear "IH". rewrite decide_False; [done|]. unfold not. intros. rewrite lookup_lt_is_Some in He1. lia.
      + iPureIntro. split_and!; try done; [set_solver-|by right;right;left;eexists|set_solver +SubainfoM].
    - iPureIntro. split_and!; try done; [set_solver-|]. by eexists. }

  have NEQeopId : e ≠ opId by unfold not; intros; apply VALM in eM; rewrite lookup_lt_is_Some in eM; lia.
  iDestruct (OmoAuth_wf with "M●2") as %[OMO_GOOD2' _].
  eapply weak_arc_insert_new_state in OMO_GOOD2 as (nstf2 & Hnstf2 & Hnstf2'); [|exact OMO_GOOD2'|done..].

  iMod ("Hclose" with "[-HΦ]") as "_".
  { repeat iExists _. iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγb2 Hγm2".
    iNext. do 4 iExists _. iExists nstf2. repeat iExists _. iCombine "⊒upds2@Vwf2 ⊒ulcks2@Vwf2 ⊒stf2w@Vwf2" as "RES".
    iDestruct (view_at_mono_2 _ Vm2 with "RES") as "(⊒upds2@Vm2 & ⊒ulcks2@Vm2 & ⊒stf2w@Vm2)"; [done|].
    iFrame "AllStrongs2' omos↦2 omow↦2 Hγu2 Hγd2 Hγl2 Hγul2 Hnsf2 esf2✓eVsf2 ewn2✓eVwn2 ⊒upds2@Vm2 ⊒ulcks2@Vm2".
    rewrite Hnstf2' /=. iFrame "⊒stf2s@Vsf2 ⊒stf2w@Vm2".
    iSplitR; last iSplitR; last iSplitR; last iSplitL; last iSplit.
    - iApply big_sepL_snoc. iFrame "AllEvents2 SeenPrevStrongopId".
    - eapply (dom_same _ _ _ ainfo2) in Hwarc2e as EQdom.
      rewrite dom_insert_L -EQdom Homow2' omo_append_w_write_op. iApply big_sepL_snoc. iSplit.
      + iApply big_sepL_forall. iIntros "%i %ew %Hew".
        iDestruct (big_sepL_lookup with "AllWeaks2") as (eVw zw) "(ew✓eVw & [%eVwEV %GEzw] & Hi)"; [exact Hew|].
        iExists eVw,zw. iFrame "ew✓eVw". iSplit; [done|]. destruct i; [done|].
        iDestruct "Hi" as (????) "(Mw◯ & ew'✓eVw' & [%Hew' %eVw'EV] & CASE)".
        iExists omow,ew',eVw',v'. iFrame "Mw◯ ew'✓eVw'". iSplit; [done|].
        iDestruct "CASE" as "[(%&%& H1 & H2 & H3 & %)|CASE]"; [|by iRight].
        iLeft. iExists _,_. iFrame "H1 H2 H3". iPureIntro. clear eVEV. des.
        * split_and!; try done. left. done.
        * split_and!; try done. right. exists e'. split; [done|]. intros. des. apply H2. split; [done|].
          have [EQ0|IN] : 0 = opId ∨ 0 ∈ dom warc2; [set_solver +H4|by rewrite lookup_lt_is_Some in He1; lia|done].
      + iExists eVwn2,(size stf2.2.1.1 + 1)%Z. iFrame "ewn2✓eVwn2". iSplit.
        { iPureIntro. rewrite eVwn2EV. split; [done|]. lia. }
        destruct (length (omo_write_op omow2)) eqn:Hlen; [done|]. rewrite -Hlen. clear Hlen n.
        iExists omow2,ewf2,eVwf2,(size stf2.2.1.1)%Z. iFrame "Mw◯2 ewf2✓eVwf2". iSplit.
        * iPureIntro. rewrite -omo_write_op_length eVwf2EV. done.
        * iLeft. iExists opId,eVop. iFrame "opId↦ewn2 opId✓eVop opId⊒ewn2". iPureIntro. split_and!; try done.
          right. exists e. split; [done|]. intros. clear eVEV. des.
          have [EQopId|IN] : 0 = opId ∨ 0 ∈ dom warc2; [set_solver +H0|by rewrite lookup_lt_is_Some in He1; lia|].
          have SZ1 : size stf2.2.1.1 = 1 by lia. apply size_1_elem_of in SZ1 as [x Hstf2]. fold_leibniz.
          apply elem_of_dom_2 in Hwarc2e. rewrite DOMwarc2 Hstf2 elem_of_singleton in Hwarc2e. subst x.
          rewrite DOMwarc2 Hstf2 elem_of_singleton in IN. done.
    - rewrite Homow2' omo_append_w_write_op. iApply big_sepL_snoc. iFrame "AllLocks2".
      iExists eVwn2,(size stf2.2.1.1 + 1)%Z. iFrame "ewn2✓eVwn2". iPureIntro. rewrite eVwn2EV. split; [done|]. intros. lia.
    - destruct (decide (opId = 0)) as [->|NEQ1]; last destruct (decide (e = 0)) as [->|NEQ2].
      + by rewrite lookup_insert.
      + rewrite lookup_insert_ne; [|done]. rewrite lookup_insert. done.
      + do 2 (rewrite lookup_insert_ne; [|done]). rewrite lookup_delete_ne; [|done].
        destruct (warc2 !! 0); [done|]. iFrame "P2".
    - iSplit; [|iPureIntro; split_and!; try done]. iLeft. iExists opId. iFrame "opId⊒ewn2".
    - iPureIntro. rewrite Hnstf2' in Hnstf2.
      eapply (warc_update_2 _ _ _ ainfo2 V2 Vp2) in Hwarc2e as H; try done; [|set_solver-].
      clear eVEV. des. split_and!; try done.
      + by rewrite Homow2' omo_append_w_write_op last_snoc.
      + rewrite eVwn2EV. rewrite size_union.
        * rewrite size_singleton. simpl.
          replace (Z.of_nat (size stf2.2.1.1) + 1)%Z with (Z.of_nat (size stf2.2.1.1 + 1)) by lia. done.
        * have NOTIN : opId ∉ stf2.2.1.1; [|set_solver +NOTIN].
          unfold not. intros. rewrite -DOMwarc2 in H2. apply VALwarc2 in H2. lia.
      + rewrite map_fold_insert_L; [|by apply frac_sum_wf|]; last first.
        { eapply (dom_same _ _ _ ainfo2) in Hwarc2e. rewrite -not_elem_of_dom -Hwarc2e.
          unfold not. intros. apply VALwarc2 in H2. lia. }
        rewrite map_fold_insert_L; [|by apply frac_sum_wf|by apply lookup_delete].
        replace (frac_sum e ainfo2 (map_fold frac_sum (qwa2 / 2)%Qp (delete e warc2))) with
          (frac_sum e ainfo1 (map_fold frac_sum (qwa2 / 2)%Qp (delete e warc2))) by done.
        rewrite -map_fold_delete_L; [|by apply frac_sum_wf|done].
        rewrite map_fold_init_frac in Hqwa2. by rewrite -Hqwa2.
      + unfold ArcsValid. intros. apply VALsarc2 in H2. rewrite app_length /=. lia.
      + unfold ArcsValid. intros. rewrite dom_insert_L in H2.
        eapply (dom_same _ _ _ ainfo2) in Hwarc2e. rewrite -Hwarc2e in H2.
        have [EQe0|e0IN] : e0 = opId ∨ e0 ∈ dom warc2; [set_solver +H2|subst e0; rewrite app_length /=; lia|].
        apply VALwarc2 in e0IN. rewrite app_length /=. lia.
      + unfold ArcsValid2. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H2. inversion H2. subst eV0. done.
        * rewrite lookup_app_1_ne in H2; [|done]. apply VALsarcwarc2 in H2 as HeV0.
          apply VALeid2 in H2 as HeV0'. destruct (eV0.(type)); try done.
          eapply (dom_same _ _ _ ainfo2) in Hwarc2e. rewrite dom_insert_L -Hwarc2e. unfold not. intros.
          have [EQe2|e2IN] : e2 = opId ∨ e2 ∈ dom warc2; [|lia|done]. set_solver +H3.
      + unfold SeenClone. intros. destruct (decide (e' = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H3. inversion H3. subst eV0. done.
        * rewrite lookup_app_1_ne in H3; [|done]. eapply SeenClone2; try done.
      + unfold SeenWeakClone. intros. destruct (decide (e' = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H3. inversion H3. subst eV0. inversion H4. subst e0.
          rewrite lookup_insert_ne in H2; [|done]. rewrite lookup_insert in H2.
          inversion H2. subst ainfo0. set_solver-.
        * rewrite lookup_app_1_ne in H3; [|done].
          destruct (decide (e0 = opId)) as [->|NEQ1]; last destruct (decide (e0 = e)) as [->|NEQ2].
          -- apply VALeid2 in H3. rewrite H4 in H3. lia.
          -- rewrite lookup_insert_ne in H2; [|done]. rewrite lookup_insert in H2. inversion H2. subst ainfo0.
             specialize (SeenWeakClone2 _ _ _ _ Hwarc2e H3 H4). set_solver +SeenWeakClone2.
          -- do 2 (rewrite lookup_insert_ne in H2; [|done]). rewrite lookup_delete_ne in H2; [|done].
             specialize (SeenWeakClone2 _ _ _ _ H2 H3 H4). set_solver +SeenWeakClone2.
      + rewrite omo_insert_w_write_op lookup_app_l; [|by rewrite take_length -omo_write_op_length; lia].
        rewrite lookup_take_Some. split; [|lia]. done.
      + eapply (dom_same _ _ _ ainfo2) in Hwarc2e. rewrite dom_insert_L -Hwarc2e DOMwarc2 /=. set_solver-.
      + by rewrite /ArcAlive Forall_app Forall_singleton.
      + unfold EventIdValid. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H2. inversion H2. subst eV0. simpl. rewrite app_length /=.
          apply VALM in eM. rewrite lookup_lt_is_Some in eM. lia.
        * rewrite lookup_app_1_ne in H2; [|done]. apply VALeid2 in H2. destruct (eV0.(type)); try done; rewrite app_length /=; lia.
      + rewrite map_fold_insert_L; [|solve_lat|]; last first.
        { eapply (dom_same _ _ _ ainfo2) in Hwarc2e as EQdom. rewrite -not_elem_of_dom -EQdom.
          unfold not. intros. apply VALwarc2 in H2. lia. }
        rewrite H {2}/view_join_total /=.
        have LEainfoV1 : ainfo.1.1.1.2 ⊑ V1 by solve_lat.
        replace (Vbs2 ⊔ (Vbw2 ⊔ V2)) with ((Vbs2 ⊔ Vbw2) ⊔ V2) by solve_lat.
        replace (((map_fold view_join_total Vp2 sarc2 ⊔ (((ainfo.1.1.1.2 ⊔ V1) ⊔ V2) ⊔ (map_fold view_join_total Vp2 warc2 ⊔ V2))) ⊔ Vsf2) ⊔ Vm2)
          with ((((map_fold view_join_total Vp2 sarc2 ⊔ map_fold view_join_total Vp2 warc2) ⊔ Vsf2) ⊔ Vm2) ⊔ V2) by solve_lat. solve_lat.
      + solve_lat.
      + unfold SeenUpgrade. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H2. inversion H2. subst eV0. done.
        * rewrite lookup_app_1_ne in H2; [|done]. apply SeenUpgrade2 in H2. destruct (eV0.(type)); try done.
          des; [by left|]. right. destruct (decide (e' = e)) as [->|NEQ'].
          -- exists e,ainfo2. rewrite lookup_insert_ne; [|done]. rewrite lookup_insert. split; [done|].
             rewrite Hwarc2e in H2. inversion H2. subst ainfo0. set_solver +H3.
          -- exists e',ainfo0. rewrite lookup_insert_ne; [|apply elem_of_dom_2, VALwarc2 in H2; lia].
             rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
      + unfold SeenDowngrade. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H2. inversion H2. subst eV0. done.
        * rewrite lookup_app_1_ne in H2; [|done]. apply SeenDowngrade2 in H2. destruct (eV0.(type)); try done.
      + unfold ArcsSeen. intros. destruct (decide (e0 = opId)) as [->|NEQ].
        * rewrite lookup_insert in H2. inversion H2. subst ainfo0. apply LEwarc2 in Hwarc2e. solve_lat.
        * rewrite lookup_insert_ne in H2; [|done]. apply H1 in H2. done.
      + rewrite /StlistValid Forall_app Forall_cons. rewrite /StlistValid Forall_lookup in VALstlist2. split_and!.
        * rewrite Forall_lookup. intros. rewrite lookup_take_Some in H2. des. eapply VALstlist2; try done.
        * intros. simpl. eapply VALstlist2; try done. set_solver +H2.
        * rewrite Forall_lookup. intros. have [x' H2'] : is_Some (stlist2 !! (gen_of eidx1 + 1 + i)).
          { eapply interp_omo_length in Hgengood2 as Hlen. inversion Hlen.
            rewrite drop_length in H5. rewrite lookup_lt_is_Some. apply lookup_lt_Some in H2. lia. }
          specialize (Hstlist2' _ _ _ H2' H2). subst x. apply VALstlist2 in H2'; [|set_solver +H3]. done.
      + destruct (decide (nsf2 = 0)); [|done]. rewrite map_fold_insert_L; [rewrite H; solve_lat|solve_lat|].
        rewrite -not_elem_of_dom. eapply (dom_same _ _ _ ainfo2) in Hwarc2e as EQdom. rewrite -EQdom.
        unfold not. intros. apply VALwarc2 in H2. lia. }

  iModIntro. wp_pures. by iApply "HΦ".
Qed.

End Arc.
