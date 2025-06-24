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


Lemma drop_arc_spec :
  drop_arc_spec' code.drop_arc ArcInv StrongArc FakeArc.
Proof.
  intros N DISJ l tid γg q M e V0 P1 P2. iIntros "%PasFrac #⊒V0 SArc P1" (Φ) "AU".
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
  iCombine "⊒M ⊒Ms ⊒Mw ⊒ainfo ⊒Mw' ⊒Ms' P1 AU" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0'") as (V0'')
    "(#⊒V0'' & %LeV0'V0'' & (#⊒M@V0'' & #⊒Ms@V0'' & #⊒Mw@V0'' & #⊒ainfo@V0'' & #⊒Mw'@V0'' & #⊒Ms'@V0'' & P1@V0'' & AU@V0''))".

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

  iMod ("Hclose" with "[-Hγb AU@V0'' M⊢Mw' M⊢Ms' P1@V0'' e↪ainfo1]") as "_".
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

  iModIntro. wp_pures. wp_bind (casʳᵉˡ(_,_,_))%E.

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

  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅ with "[$Ms●2 $⊒Ms' $omos↦2 $⊒V1]"); try done; [solve_ndisj|].
  iIntros (b2 es2 gens2 vs2 Vs2 V2 mos2' omos2' eVs2 eVsn2)
    "(Pures & #MAXes2 & #es2✓eVs2 & #esn2✓eVsn2 & Ms●2 & #⊒V2 & #⊒Ms2@V2 & omos↦2 & CASE)".
  iDestruct "Pures" as %(Eqgens2 & eVs2EV & LeV1V2).
  iDestruct "CASE" as "[(Pures & _ & #es2=esn2 & RCOMMIT) | [Pures sVs2]]".
  { (* CAS failed, try again *)
    iDestruct "Pures" as %(-> & NEQvs2 & -> & -> & eVsn2EV & eVsn2SYNC).

    set ainfo2 := (ainfo1.1.1.1.1, ainfo1.1.1.1.2 ⊔ V2, ainfo1.1.1.2, ainfo1.1.2, cas_only).
    set sarc2' := <[e := ainfo2]> (delete e sarc2).
    iDestruct (ghost_map_lookup with "Hγsa2 e↪ainfo1") as %Hsarc2e.
    iMod (ghost_map_delete with "Hγsa2 e↪ainfo1") as "Hγsa2".
    iMod (ghost_map_insert e ainfo2 with "Hγsa2") as "[Hγsa2 e↪ainfo2]"; [by apply lookup_delete|].

    iMod ("Hclose" with "[-Hγb AU@V0'' M⊢Mw' M⊢Ms' P1@V0'' e↪ainfo2]") as "_".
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

    iModIntro. wp_if. iDestruct (view_at_elim with "⊒V0'' AU@V0''") as "AU".
    iDestruct (view_at_elim with "⊒V0'' P1@V0''") as "P1".
    iApply ("IH" $! ainfo2 with "[] [] [] Hγb e↪ainfo2 P1 AU []"); try done.
    replace ainfo2.1.1.1.2 with V2 by solve_lat. iFrame "⊒V2". }

  (* CAS success *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "sVs2" as (Vm2) "((%Hmos2' & -> & %eVsn2EV & %eVsn2SYNC & %LeVs2Vm2 & %NEqVs2Vm2 & %NLeV2Vs2 & %NEqV1V2 & %LeV2Vm2) &
    #⊒Ms2@Vm2 & #⊒Vm2 & WCOMMIT)".
  replace (length omos2 - 1) with (Init.Nat.pred (length omos2)) in Eqgens2 by lia.
  rewrite omo_write_op_length -last_lookup LASTesf2 in Eqgens2. inversion Eqgens2. subst es2. clear Eqgens2.
  iDestruct (OmoEinfo_agree with "esf2✓eVsf2 es2✓eVs2") as %<-. rewrite eVsf2EV in eVs2EV. inversion eVs2EV. subst nsf2 Vs2.
  iDestruct (ghost_map_lookup with "Hγsa2 e↪ainfo1") as %Hsarc2e.
  have NZSZstf2 : size stf2.1.1.1 ≠ 0.
  { unfold not. intros ZSZstf2. apply size_empty_inv in ZSZstf2. fold_leibniz. rewrite ZSZstf2 dom_empty_iff_L in DOMsarc2.
    rewrite DOMsarc2 in Hsarc2e. done. }
  have EQsz : size stf2.1.1.1 = S (size stf2.1.1.1 - 1) by lia. rewrite {1}EQsz. clear EQsz.

  destruct (decide (size stf2.1.1.1 = 1)) as [EqSZstf2|NEqSZstf2].
  - (* Current StrongArc is the last one. Commit [StrongDrop e true] *)
    set V2' := V2 ⊔ Vm2.
    set opId := length E2.
    set M2 : eView := {[opId]} ∪ (M ∪ stf2.1.2 ∪ dgds2).
    set eVop := mkOmoEvent (StrongDrop e true) V2' M2.
    set E2' := E2 ++ [eVop].
    set nstf2 : arc_state := ((∅, stf2.1.1.2, stf2.1.2), stf2.2).
    have LeVp2ainfo1 : Vp2 ⊑ ainfo1.1.1.1.2 by eapply LEsarc2.

    (* Collect all StrongArc fractions *)
    apply size_1_elem_of in EqSZstf2 as [x Hstf2]. fold_leibniz.
    rewrite Hstf2 in DOMsarc2. apply dom_singleton_inv_L in DOMsarc2 as [x' Hsarc2].
    rewrite Hsarc2 lookup_singleton_Some in Hsarc2e. destruct Hsarc2e as [-> ->].
    rewrite Hsarc2 map_fold_singleton_frac_sum /frac_sum /= in Hqsa2.

    iDestruct "Hnsf2" as "(P1@Vp2 & (P1@Vsf2 & #⊒dgds2@Vsf2 & #⊒lcks2@Vsf2) & (%eV0 & #e0✓eV0 & %eV0EV) & e0↪ainfo & Hγb' & Hγul' & ->)".
    iDestruct (ghost_map_lookup with "Hγwa2 e0↪ainfo") as %Hwarc2e0.
    iAssert (@{V2'} P1 1%Qp)%I with "[P1@V0'' P1@Vp2 P1@Vsf2]" as "P1@V2'".
    { iDestruct (view_at_mono_2 _ V2' with "P1@Vp2") as "P1@V2'a"; [solve_lat|].
      iDestruct (view_at_mono_2 _ V2' with "P1@Vsf2") as "P1@V2'b"; [solve_lat|].
      iDestruct (view_at_mono_2 _ V2' with "P1@V0''") as "P1@V2'c"; [solve_lat|].
      iCombine "P1@V2'a P1@V2'b P1@V2'c" as "P1@V2'". rewrite Qp.add_assoc -EQqsa2 Qp.add_comm Hqsa2. iFrame. }

    set lcks2' := lcks2 ∪ Mw.
    set dgds2' := dgds2 ∪ M.
    iMod (ghost_var_update lcks2' with "Hγl2") as "[Hγl2 _]".
    iMod (ghost_var_update dgds2' with "Hγd2") as "[Hγd2 Hγd]".

    set ainfo2 := ((1/2)%Qp, ainfo1.1.1.1.2 ⊔ V2', ainfo1.1.1.2, ainfo1.1.2 ∪ lcks2, cas_only).
    set warc2' := <[0 := ainfo2]> (delete 0 warc2).
    set sarc2' := delete e sarc2.
    iMod (ghost_map_delete with "Hγwa2 e0↪ainfo") as "Hγwa2".
    iMod (ghost_map_insert 0 ainfo2 with "Hγwa2") as "[Hγwa2 e0↪ainfo2]"; [by apply lookup_delete|].
    iMod (ghost_map_delete with "Hγsa2 e↪ainfo1") as "Hγsa2".
    iCombine "Hγb2 Hγb" as "Hγb2". replace (qsa2/2 + qwa2/2 + ainfo.1.1.1.1/2)%Qp with (1/2 + qwa2/2)%Qp; last first.
    { rewrite -Qp.add_assoc (Qp.add_comm _ (ainfo.1.1.1.1/2)%Qp) Qp.add_assoc -(Qp.div_add_distr qsa2 ainfo.1.1.1.1).
      rewrite (Qp.add_comm _ ainfo.1.1.1.1) Hqsa2. done. }

    iAssert (|={_,_}=> @{V2'} ((emp -∗ Φ #true) ∗ OmoAuth γg γs2 (1/2)%Qp E2' (omo_append_w omo2 opId []) (stlist2 ++ [nstf2]) _ ∗
        OmoEinfo γg opId eVop ∗ OmoCW γg γes opId (length Es2) ∗ OmoHb γg γes opId (length Es2) ∗ OmoSnap γg γs2 opId nstf2))%I
          with "[AU@V0'' M●2 e0↪ainfo2 Hγb' Hγul' Hγd P1@V2' WCOMMIT]" as ">(HΦ & M●2 & #opId✓eVop & #opId↦esn2 & #opId⊒esn2 & #opId↪nstf2)".
    { iAssert (@{V2'} ⊒V2')%I with "[]" as "#⊒V2'@V2'"; [done|].
      iCombine "M●2 e0↪ainfo2 Hγb' Hγul' Hγd WCOMMIT P1@V2' ⊒M@V0'' ⊒Mw@V0'' ⊒Ms@V0'' ⊒stf2s@Vsf2 ⊒lcks2@Vsf2 ⊒Ms2@V2 ⊒dgds2@Vsf2 e0✓eV0 HN AInv" as "RES".
      iDestruct (view_at_objective_iff _ V2' with "RES") as "RES".
      iDestruct (view_at_mono_2 _ V2' with "AU@V0''") as "AU@V2'"; [solve_lat|].
      iCombine "AU@V2' ⊒V2'@V2' RES" as "RES". rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].

      iIntros "(AU & #⊒V2' & (M●2 & e0↪ainfo2 & Hγb' & Hγul' & Hγd & WCOMMIT & P1@V2' & #⊒M@V0'' & #⊒Mw@V0''
        & #⊒Ms@V0'' & #⊒stf2s@Vsf2 & #⊒lcks2@Vsf2 & #⊒Ms2@V2 & #⊒dgds2@Vsf2 & #e0✓eV0 & #HN & #AInv))".
      iDestruct (view_at_mono_2 _ V2' with "⊒M@V0''") as "⊒M@V2'"; [solve_lat|].
      iDestruct (view_at_mono_2 _ V2' with "⊒stf2s@Vsf2") as "⊒stf2s@V2'"; [solve_lat|].
      iDestruct (view_at_mono_2 _ V2' with "⊒lcks2@Vsf2") as "⊒lcks2@V2'"; [solve_lat|].
      iDestruct (view_at_mono_2 _ V2' with "⊒dgds2@Vsf2") as "⊒dgds2@V2'"; [solve_lat|].
      iDestruct (view_at_mono_2 _ V2' with "⊒Mw@V0''") as "⊒Mw@V2'"; [solve_lat|].
      iDestruct (OmoEview_union_obj with "⊒M@V2' ⊒stf2s@V2'") as "⊒M'@V2'".
      iDestruct (OmoEview_union_obj with "⊒M'@V2' ⊒dgds2@V2'") as "⊒M''@V2'".
      iDestruct (OmoEview_union_obj with "⊒Mw@V2' ⊒lcks2@V2'") as "⊒Mw'@V2'".

      iMod "AU" as (????) "[>M●2' [_ Commit]]".
      iDestruct (OmoAuth_agree with "M●2 M●2'") as %(<- & <- & <- & <-). iCombine "M●2 M●2'" as "M●2".
      iMod (OmoAuth_insert_last with "M●2 ⊒M''@V2' WCOMMIT []") as "(M●2 & #⊒M2@V2' & #opId↦esn2 & #opId✓eVop & #eVop↪nstf2 & WCOMMIT)".
      { have ? : step opId eVop stf2 nstf2; [|done]. eapply arc_step_StrongDrop_last; try done; [set_solver-|solve_lat]. }
      iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ (length Es2) ({[length Es2]} ∪ Ms') with "M●2 [] opId✓eVop") as "[M●2 #opId⊒esn2]".
      { set_solver-. } { iFrame "⊒Ms2@V2". }
      iDestruct (OmoHbToken_finish with "M●2") as "[M●2 M●2']".

      iMod ("Commit" $! true V2' nstf2 M2 with "[$⊒V2' $M●2' $WCOMMIT $P1@V2' e0↪ainfo2 Hγb' Hγul' Hγd]") as "HΦ".
      { iSplitR; [iPureIntro; split_and!; try done; try solve_lat; set_solver-|].
        do 14 iExists _. iExists opId,eV0,eVop. repeat iExists _.
        iFrame "HN AInv ⊒M2@V2' ⊒Ms@V0'' ⊒Mw'@V2' e0✓eV0 opId✓eVop e0↪ainfo2 Hγb' Hγul' Hγd". iSplit.
        - iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. clear -LeV0'V0'' LeV0''V1 LeV1V2. solve_lat.
        - iPureIntro. split_and!; try done; [set_solver-|by exists e|set_solver +SubainfoM|].
          subst ainfo2 ainfo1. simpl in *. have Sub : ulcks2 ⊆ ainfo.1.2 ∪ lcks2; [|set_solver +SubainfoMw Sub].
          rewrite elem_of_subseteq. intros. apply SeenUnlock2 in H. clear eVEV. des; [set_solver +H|].
          rewrite Hsarc2 lookup_singleton_Some in H. destruct H as [<- <-]. simpl in *. set_solver +H1. }

      iModIntro. iFrame "HΦ M●2 opId✓eVop opId↦esn2 opId⊒esn2 eVop↪nstf2". }

    rewrite !view_at_objective_iff.

    iMod (CWMono_insert_last_last (wr_event (length omo2)) with "Hγm2 M●2 Ms●2 opId↦esn2")
      as "(Hγm2 & #MONO✓opId & M●2 & Ms●2)".
    { by rewrite lookup_omo_wr_event omo_append_w_write_op omo_write_op_length lookup_app_1_eq. }
    { by rewrite omo_append_w_length /= Nat.add_sub. }

    iAssert (AllStrongsInner γg γes γs2 γss γm (length (omo_write_op omos2)) (length Es2))%I with "[-]" as "#NewStrongInner".
    { iExists opId,nstf2,eVsn2. subst nstf2. rewrite eVsn2EV -H0 Hstf2 size_singleton size_empty.
      replace (Z.of_nat 1 - 1)%Z with (Z.of_nat 0) by lia. iFrame "opId↦esn2 opId⊒esn2 opId↪nstf2 esn2✓eVsn2 MONO✓opId". iSplit; [done|].
      rewrite -{1}omo_write_op_length. replace (length omos2) with (S (length omos2 - 1)) by lia.
      iDestruct (big_sepL_lookup with "AllStrongs2") as (ef2 stf2' eVsf2')
        "(ef2↦esf2 & _ & ef2↪stf2' & esf2✓eVsf2' & _ & %eVsf2'EV & _)"; [rewrite last_lookup in LASTesf2;exact LASTesf2|].
      iDestruct (OmoEinfo_agree with "esf2✓eVsf2 esf2✓eVsf2'") as %<-.
      rewrite eVsf2EV /= in eVsf2'EV. inversion eVsf2'EV.
      have EQsz : size stf2.1.1.1 = size stf2'.1.1.1 by lia. clear H1.

      iDestruct (OmoAuth_OmoCW_l with "M●2 ef2↦esf2") as %[eVf2 HeVf2].
      iDestruct (OmoEinfo_get with "M●2") as "#ef2✓eVf2"; [exact HeVf2|].
      iAssert (⌜ opId ≠ ef2 ⌝)%I with "[-]" as %NEQef2.
      { iIntros "%EQef2". subst ef2. iDestruct (OmoCW_agree_1 with "opId↦esn2 ef2↦esf2") as %[_ <-].
        rewrite last_lookup -lookup_omo_wr_event in LASTesf2. eapply lookup_omo_event_valid in LASTesf2; [|done].
        rewrite lookup_lt_is_Some in LASTesf2. lia. }
      iDestruct (OmoLt_get_append_w with "M●2 ef2✓eVf2") as "#ef2<opId"; [done|].

      iExists omos2,ef2,esf2,eVop,eVsf2,stf2'. iFrame "Ms◯2 ef2↦esf2 opId✓eVop esf2✓eVsf2 ef2↪stf2' ef2<opId". iPureIntro.
      replace (length (omo_write_op omos2) - 1) with (Init.Nat.pred (length (omo_write_op omos2))) by lia.
      rewrite -last_lookup -EQsz eVsf2EV /=. split_and!; try done. right. rewrite Hstf2 size_singleton. split; [lia|]. by exists e,true. }

    iDestruct (AllEvents_after_strong_write_event with "AllEvents2 M●2 opId↦esn2 opId⊒esn2 MONO✓opId") as "#AllEvents2'"; [done|done|].

    iMod ("Hclose" with "[-HΦ]") as "_".
    { repeat iExists _. iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγm2 Hγb2". rewrite omo_append_w_write_op.
      iNext. do 4 iExists _. iExists nstf2,_,_,_,_,0,_. iExists Vm2,Vwf2,Vp2,(1/2)%Qp,(1/2)%Qp. repeat iExists _.
      eapply (dom_same _ _ _ ainfo2) in Hwarc2e0 as EQdom. rewrite -EQdom lookup_insert.
      iFrame "AllEvents2' AllWeaks2 omos↦2 omow↦2 Hγu2 Hγd2 Hγl2 Hγul2 esn2✓eVsn2 ewf2✓eVwf2".
      iFrame "⊒upds2@Vwf2 ⊒ulcks2@Vwf2 ⊒stf2s@Vsf2 ⊒stf2w@Vwf2". iSplitR; last iSplitR; last iSplitL.
      - iApply big_sepL_snoc. iFrame "AllStrongs2 NewStrongInner".
      - rewrite Hsarc2 delete_singleton. iApply big_sepL_forall. iIntros "%i %ew %Hew".
        iDestruct (big_sepL_lookup with "AllLocks2") as (eVw zw) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
        iExists eVw,zw. iFrame "ew✓eVw". iPureIntro. split; [done|]. intros. apply COND in H. clear eVEV. des; [by left;set_solver +H|].
        rewrite lookup_singleton_Some in H. destruct H as [<- <-]. left. set_solver +H1 SubainfoMw.
      - destruct ty2.
        + iDestruct "Hty2" as "[[H|[(%e' & %ainfo' & %Hsarc2e' & %ewf2IN)|%ZSZ]] H']"; iFrame "H'"; (by iRight; iRight).
        + iDestruct "Hty2" as %(H1 & H2 & H3 & H4). exfalso. clear eVEV. des. rewrite Hsarc2 lookup_singleton_Some in H5.
          destruct H5 as [<- <-]. subst ainfo1. done.
      - iPureIntro. eapply (warc_update_snoc_1 _ _ _ ainfo2 _ _ eVop sarc2 sarc2') in Hwarc2e0 as H; try done; last first.
        { subst sarc2'. rewrite Hsarc2 delete_singleton dom_empty_L /=. done. } { apply delete_subseteq. } { simpl. solve_lat. }
        eapply (warc_update_2 _ _ _ ainfo2 V2') in Hwarc2e0 as H1; try done; [|solve_lat].
        rewrite !last_snoc eVsn2EV -H0 Hstf2 size_singleton !EQdom Qp.half_half. replace (Z.of_nat 1 - 1)%Z with (Z.of_nat 0) by lia.
        clear eVEV. des. split_and!; try done.
        + by rewrite Hsarc2 delete_singleton map_fold_empty.
        + rewrite omo_append_w_write_op lookup_app_1_ne; [done|]. rewrite -omo_write_op_length. lia.
        + by rewrite Hsarc2 delete_singleton dom_empty_L.
        + by rewrite /ArcAlive Forall_app Forall_singleton.
        + eapply EventIdValid_update; try done. simpl. apply VALM in eM. rewrite lookup_lt_is_Some in eM. done.
        + rewrite H1. rewrite (map_fold_delete_L _ _ e ainfo1 sarc2) in LeVbs2Vbw2; [|solve_lat|by rewrite Hsarc2 lookup_singleton].
          replace ((Vbs2 ⊔ V2) ⊔ Vbw2) with ((Vbs2 ⊔ Vbw2) ⊔ V2) by solve_lat.
          replace (((view_join_total e ainfo1 (map_fold view_join_total Vp2 (delete e sarc2)) ⊔ map_fold view_join_total Vp2 warc2) ⊔ Vsf2) ⊔ Vwf2) with
            (((map_fold view_join_total Vp2 (delete e sarc2) ⊔ map_fold view_join_total Vp2 warc2) ⊔ Vsf2) ⊔ Vwf2 ⊔ V1) in LeVbs2Vbw2; [|solve_lat].
          replace (((map_fold view_join_total Vp2 (delete e sarc2) ⊔ (map_fold view_join_total Vp2 warc2 ⊔ V2')) ⊔ Vm2) ⊔ Vwf2) with
            ((((map_fold view_join_total Vp2 (delete e sarc2) ⊔ map_fold view_join_total Vp2 warc2) ⊔ Vm2) ⊔ Vwf2) ⊔ V2'); [|solve_lat].
          have LE : Vbs2 ⊔ Vbw2 ⊑ ((map_fold view_join_total Vp2 (delete e sarc2) ⊔ map_fold view_join_total Vp2 warc2) ⊔ Vm2) ⊔ Vwf2; [|solve_lat].
          clear -LeVbs2Vbw2 LeV1V2 LeV2Vm2 LeVs2Vm2. solve_lat.
        + subst nstf2. simpl. solve_lat.
        + subst E2'. unfold SeenUpgrade. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H10. inversion H10. subst eV1. done.
          * rewrite lookup_app_1_ne in H10; [|done]. apply SeenUpgrade2 in H10. destruct (eV1.(type)); try done. des; [by left|].
            right. destruct (decide (e' = 0)) as [->|NEQ'].
            -- rewrite Hwarc2e0 in H10. inversion H10. subst ainfo0. simpl in *. done.
            -- exists e',ainfo0. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
        + subst E2'. unfold SeenDowngrade. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H10. inversion H10. subst eV1. done.
          * rewrite lookup_app_1_ne in H10; [|done]. apply SeenDowngrade2 in H10. destruct (eV1.(type)); try done. des; [by left;set_solver +H10|].
            rewrite Hsarc2 lookup_singleton_Some in H10. destruct H10 as [<- <-]. left. set_solver +SubainfoM H11.
        + rewrite Hsarc2 delete_singleton. unfold SeenUnlock. intros. left. subst lcks2'. simpl. apply SeenUnlock2 in H10. des; [set_solver +H10|].
          rewrite Hsarc2 lookup_singleton_Some in H10. destruct H10 as [<- <-]. set_solver +H11 SubainfoMw.
        + unfold ArcsSeen. intros. rewrite lookup_delete_Some in H10. destruct H10 as [_ H10]. apply LEsarc2 in H10. done.
        + rewrite /StlistValid Forall_app Forall_singleton. split; [done|]. intros. done.
        + simpl in *. rewrite H1. solve_lat. }

    iModIntro. wp_pures. rewrite bool_decide_true; [|by rewrite Hstf2 size_singleton; lia].
    wp_apply (wp_acq_fence with "⊒Vm2"); [solve_ndisj|]. iClear "⊒Vm2". iIntros "#⊒Vm2". iCombine "⊒V2 ⊒Vm2" as "⊒V2'".
    rewrite monPred_in_view_op. iDestruct (view_at_elim with "⊒V2' HΦ") as "HΦ". wp_pures. by iApply "HΦ".
  - (* Current StrongArc is not the last one. Commit [StrongDrop e false] *)
    have LeV0V2 : V0 ⊑ V2 by solve_lat.
    set opId := length E2.
    set M2 : eView := {[opId]} ∪ M.
    set eVop := mkOmoEvent (StrongDrop e false) V2 M2.
    set E2' := E2 ++ [eVop].
    set nstf2 : arc_state := ((stf2.1.1.1 ∖ {[e]}, stf2.1.1.2 ⊔ V2, stf2.1.2 ∪ M2), stf2.2).
    have LeVp2ainfo1 : Vp2 ⊑ ainfo1.1.1.1.2 by eapply LEsarc2.

    have SSub : {[e]} ⊂ stf2.1.1.1.
    { apply elem_of_dom_2 in Hsarc2e. rewrite DOMsarc2 in Hsarc2e.
      destruct (decide (stf2.1.1.1 = {[e]})) as [EQstf2|NEQstf2]; [|set_solver +Hsarc2e NEQstf2].
      apply (f_equal size) in EQstf2. rewrite size_singleton in EQstf2. done. }

    iDestruct (view_at_elim with "⊒V0'' AU@V0''") as "AU".
    iMod "AU" as (????) "[>M●2' [_ Commit]]".
    iDestruct (OmoAuth_agree with "M●2 M●2'") as %(<- & <- & <- & <-). iCombine "M●2 M●2'" as "M●2".
    iDestruct (view_at_mono_2 _ V2 with "⊒M@V0''") as "⊒M@V2"; [solve_lat|].
    iMod (OmoAuth_insert_last with "M●2 ⊒M@V2 WCOMMIT []") as "(M●2 & #⊒M2@V2 & #opId↦esn2 & #opId✓eVop & #opId↪nstf2 & WCOMMIT)".
    { have ? : step opId eVop stf2 nstf2; [by eapply arc_step_StrongDrop; try done; set_solver-|iPureIntro; split_and!; try done]. }
    iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ (length Es2) ({[length Es2]} ∪ Ms') with "M●2 [] opId✓eVop") as "[M●2 #opId⊒esn2]".
    { set_solver-. } { iFrame "⊒Ms2@V2". }

    iAssert (|==> OmoAuth γg γs2 1 (E2 ++ [eVop]) (omo_append_w omo2 opId []) (stlist2 ++ [nstf2]) _ ∗
        (⌜ ewf2 ∈ ainfo1.1.2 ⌝ -∗ OmoHb γg γew opId ewf2))%I with "[M●2]" as ">[[M●2 M●2'] #opId⊒ewf2]".
    { destruct (decide (ewf2 ∈ ainfo1.1.2)) as [ewf2IN|ewf2NIN].
      - iDestruct (view_at_mono_2 _ V2 with "⊒Mw@V0''") as "⊒Mw@V2"; [solve_lat|].
        iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ ewf2 Mw with "M●2 [] opId✓eVop") as "[M●2 #opId⊒ewf2]".
        { set_solver +SubainfoMw ewf2IN. } { iFrame "⊒Mw@V2". }
        iDestruct (OmoHbToken_finish with "M●2") as "M●2".
        iModIntro. iFrame "M●2". iIntros "_". iFrame "opId⊒ewf2".
      - iModIntro. iDestruct (OmoHbToken_finish with "M●2") as "M●2". iFrame "M●2". iIntros "%ewf2IN". done. }

    iMod ("Commit" $! false V2 nstf2 M2 with "[$⊒V2 $M●2' $WCOMMIT $⊒M2@V2]") as "HΦ".
    { iPureIntro. split_and!; try done. set_solver-. }

    iMod (CWMono_insert_last_last (wr_event (length omo2)) with "Hγm2 M●2 Ms●2 opId↦esn2")
      as "(Hγm2 & #MONO✓opId & M●2 & Ms●2)".
    { by rewrite lookup_omo_wr_event omo_append_w_write_op omo_write_op_length lookup_app_1_eq. }
    { by rewrite omo_append_w_length /= Nat.add_sub. }

    iAssert (AllStrongsInner γg γes γs2 γss γm (length (omo_write_op omos2)) (length Es2))%I with "[-]" as "#NewStrongInner".
    { iExists opId,nstf2,eVsn2. subst nstf2. rewrite eVsn2EV -H0 size_difference; [|set_solver +SSub]. rewrite size_singleton.
      replace (Z.of_nat (size stf2.1.1.1) - 1)%Z with (Z.of_nat (size stf2.1.1.1 - 1)) by lia.
      iFrame "opId↦esn2 opId⊒esn2 opId↪nstf2 esn2✓eVsn2 MONO✓opId". iSplit; [done|].
      rewrite -{1}omo_write_op_length. replace (length omos2) with (S (length omos2 - 1)) by lia.
      iDestruct (big_sepL_lookup with "AllStrongs2") as (ef2 stf2' eVsf2')
        "(ef2↦esf2 & _ & ef2↪stf2' & esf2✓eVsf2' & _ & %eVsf2'EV & _)"; [rewrite last_lookup in LASTesf2;exact LASTesf2|].
      iDestruct (OmoEinfo_agree with "esf2✓eVsf2 esf2✓eVsf2'") as %<-.
      rewrite eVsf2EV /= in eVsf2'EV. inversion eVsf2'EV.
      have EQsz : size stf2.1.1.1 = size stf2'.1.1.1 by lia. clear H1.

      iDestruct (OmoAuth_OmoCW_l with "M●2 ef2↦esf2") as %[eVf2 HeVf2].
      iDestruct (OmoEinfo_get with "M●2") as "#ef2✓eVf2"; [exact HeVf2|].
      iAssert (⌜ opId ≠ ef2 ⌝)%I with "[-]" as %NEQef2.
      { iIntros "%EQef2". subst ef2. iDestruct (OmoCW_agree_1 with "opId↦esn2 ef2↦esf2") as %[_ <-].
        rewrite last_lookup -lookup_omo_wr_event in LASTesf2. eapply lookup_omo_event_valid in LASTesf2; [|done].
        rewrite lookup_lt_is_Some in LASTesf2. lia. }
      iDestruct (OmoLt_get_append_w with "M●2 ef2✓eVf2") as "#ef2<opId"; [done|].

      iExists omos2,ef2,esf2,eVop,eVsf2,stf2'. iFrame "Ms◯2 ef2↦esf2 opId✓eVop esf2✓eVsf2 ef2↪stf2' ef2<opId". iPureIntro.
      replace (length (omo_write_op omos2) - 1) with (Init.Nat.pred (length (omo_write_op omos2))) by lia.
      rewrite -last_lookup -EQsz eVsf2EV /=. split_and!; try done. right. split; [done|]. exists e,false. done. }

    iDestruct (AllEvents_after_strong_write_event with "AllEvents2 M●2 opId↦esn2 opId⊒esn2 MONO✓opId") as "#AllEvents2'"; [done|done|].

    iDestruct "Hnsf2" as "(P1@Vp2 & (P1@Vsf2 & #⊒dgds2@Vsf2 & #⊒lcks2@Vsf2) & (%eV0 & #e0✓eV0 & %eV0EV) & e0↪ainfo & Hγb' & Hγul' & ->)".
    iDestruct (ghost_map_lookup with "Hγwa2 e0↪ainfo") as %Hwarc2e0.
    set lcks2' := lcks2 ∪ Mw. set dgds2' := dgds2 ∪ M. set sarc2' := delete e sarc2.
    iMod (ghost_var_update lcks2' with "Hγl2") as "Hγl2".
    iMod (ghost_var_update dgds2' with "Hγd2") as "Hγd2".
    iMod (ghost_map_delete with "Hγsa2 e↪ainfo1") as "Hγsa2".
    iCombine "P1@V0'' ⊒M@V0'' ⊒Mw@V0''" as "RES@V0''".
    iCombine "P1@Vsf2 ⊒dgds2@Vsf2 ⊒lcks2@Vsf2 ⊒stf2s@Vsf2" as "RES@Vsf2".
    iDestruct (view_at_mono_2 _ Vm2 with "RES@V0''") as "(P1@Vm2a & #⊒M@Vm2 & #⊒Mw@Vm2)"; [solve_lat|].
    iDestruct (view_at_mono_2 _ Vm2 with "RES@Vsf2") as "(P1@Vm2b & #⊒dgds2@Vm2 & #⊒lcks2@Vm2 & #⊒stf2s@Vm2)"; [solve_lat|].
    iDestruct (view_at_mono_2 _ Vm2 with "⊒M2@V2") as "⊒M2@Vm2"; [solve_lat|].
    iDestruct (OmoEview_union_obj with "⊒lcks2@Vm2 ⊒Mw@Vm2") as "#⊒lcks2'@Vm2".
    iDestruct (OmoEview_union_obj with "⊒dgds2@Vm2 ⊒M@Vm2") as "⊒dgds2'@Vm2".
    iDestruct (OmoEview_union_obj with "⊒stf2s@Vm2 ⊒M2@Vm2") as "⊒nstf2s@Vm2".
    (* iDestruct (view_at_elim with "⊒V0'' HP1@V0''") as "HP1". iDestruct ("HP1" $! ainfo1.1.1.1.1 qsa2b) as "HP1'". *)
    replace ainfo.1.1.1.1 with ainfo1.1.1.1.1 by done.
    iCombine "Hγb2 Hγb" as "Hγb2". iCombine "P1@Vm2a P1@Vm2b" as "P1@Vm2".
    replace (qsa2/2 + qwa2/2 + ainfo1.1.1.1.1/2)%Qp with ((qsa2 + ainfo1.1.1.1.1)/2 + qwa2/2)%Qp; last first.
    { by rewrite Qp.div_add_distr -(Qp.add_assoc _ (ainfo1.1.1.1.1/2)%Qp) (Qp.add_comm (ainfo1.1.1.1.1/2)%Qp) Qp.add_assoc. }

    iMod ("Hclose" with "[-HΦ]") as "_".
    { repeat iExists _. iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγm2 Hγb2". rewrite omo_append_w_write_op.
      iNext. do 4 iExists _. iExists nstf2,_,_,_,_,(size st1.1.1.1 - 1),_. iExists Vm2,Vwf2,Vp2. repeat iExists _.
      iFrame "AllEvents2' AllWeaks2 omos↦2 omow↦2 Hγu2 Hγd2 Hγl2 Hγul2 esn2✓eVsn2 ewf2✓eVwf2 P2".
      have EQ : size st1.1.1.1 - 1 = S (size st1.1.1.1 - 2) by lia. rewrite {1}EQ. clear EQ.
      iFrame "⊒upds2@Vwf2 ⊒ulcks2@Vwf2 ⊒nstf2s@Vm2 ⊒stf2w@Vwf2 P1@Vm2 P1@Vp2 ⊒lcks2'@Vm2 ⊒dgds2'@Vm2 e0↪ainfo Hγb' Hγul'".
      iSplitR; last iSplitR; last iSplitR; last iSplitL.
      - iApply big_sepL_snoc. iFrame "AllStrongs2 NewStrongInner".
      - iApply big_sepL_forall. iIntros "%i %ew %Hew".
        iDestruct (big_sepL_lookup with "AllLocks2") as (eVw zw) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
        iExists eVw,zw. iFrame "ew✓eVw". iPureIntro. split; [done|]. intros. apply COND in H. clear eVEV. des; [by left;set_solver +H|].
        destruct (decide (e0 = e)) as [->|NEQ].
        + rewrite Hsarc2e in H. inversion H. subst ainfo0. left. set_solver +H1 SubainfoMw.
        + right. exists e0,ainfo0. rewrite lookup_delete_ne; [|done]. done.
      - iSplit; [|done]. iExists eV0. iFrame "e0✓eV0". done.
      - destruct ty2.
        + iDestruct "Hty2" as "[[H|[(%e' & %ainfo' & %Hsarc2e' & %ewf2IN)|%ZSZ]] H']";
          iFrame "H'"; [by iLeft; iFrame "H"|..|done]. destruct (decide (e' = e)) as [->|NEQ].
          * rewrite Hsarc2e in Hsarc2e'. inversion Hsarc2e'. subst ainfo'. iLeft. iExists opId. iApply "opId⊒ewf2". done.
          * iRight. iLeft. iExists e',ainfo'. iPureIntro. by rewrite lookup_delete_ne.
        + iDestruct "Hty2" as %(H1 & H2 & H3 & H4). iPureIntro. clear eVEV. des. split_and!; try done. have NEQ : e0 ≠ e.
          { unfold not. intros. subst e0. rewrite Hsarc2e in H5. inversion H5. subst ainfo0 ainfo1. simpl in *. done. }
          exists e0,ainfo0. split_and!; try done; [set_solver +H3 NEQ|]. by rewrite lookup_delete_ne.
      - iPureIntro. subst nstf2. simpl in *. rewrite !last_snoc eVsn2EV size_difference; [|set_solver +SSub].
        replace (Z.of_nat (size st1.1.1.1) - 1)%Z with (Z.of_nat (size st1.1.1.1 - 1)) by lia.
        have EQsz : size stf2.1.1.1 = size st1.1.1.1 by lia. clear H0. rewrite -!EQsz size_singleton dom_delete_L -DOMsarc2.
        clear eVEV. split_and!; try done.
        + rewrite (map_fold_delete_L _ _ e ainfo1 sarc2) in Hqsa2; [|by apply frac_sum_wf|done]. rewrite {1}/frac_sum /= in Hqsa2.
          rewrite Qp.add_comm map_fold_init_frac_op. done.
        + unfold ArcsValid. intros. have H' : e0 ∈ dom sarc2 by set_solver +H. apply VALsarc2 in H'. rewrite app_length /=. lia.
        + unfold ArcsValid. intros. apply VALwarc2 in H. rewrite app_length /=. lia.
        + unfold ArcsValid2. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H. inversion H. subst eV1. simpl. set_solver-.
          * rewrite lookup_app_1_ne in H; [|done]. apply VALsarcwarc2 in H. destruct (eV1.(type)); try done;
            (destruct (decide (e2 = e)) as [->|NEQ']; [set_solver-|]); set_solver +H NEQ'.
        + unfold SeenClone. intros. destruct (decide (e' = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H0. inversion H0. subst eV1. done.
          * rewrite lookup_app_1_ne in H0; [|done]. eapply SeenClone2; try done. rewrite lookup_delete_Some in H. by des.
        + unfold SeenWeakClone. intros. destruct (decide (e' = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H0. inversion H0. subst eV1. done.
          * rewrite lookup_app_1_ne in H0; [|done]. by eapply SeenWeakClone2.
        + rewrite omo_append_w_write_op lookup_app_1_ne; [done|]. rewrite -omo_write_op_length. lia.
        + by rewrite (Qp.add_comm ainfo.1.1.1.1) Qp.add_assoc EQqsa2.
        + by rewrite /ArcAlive Forall_app Forall_singleton.
        + eapply EventIdValid_update; [done|]. simpl. apply VALM in eM. rewrite lookup_lt_is_Some in eM. done.
        + rewrite (map_fold_delete_L _ _ e ainfo1 sarc2) in LeVbs2Vbw2; [|solve_lat|done].
          replace ((Vbs2 ⊔ V2) ⊔ Vbw2) with ((Vbs2 ⊔ Vbw2) ⊔ V2) by solve_lat.
          have LE : ainfo1.1.1.1.2 ⊑ V2 by clear -LeV0'V0'' LeV0''V1 LeV1V2; solve_lat.
          replace (((view_join_total e ainfo1 (map_fold view_join_total Vp2 (delete e sarc2)) ⊔ map_fold view_join_total Vp2 warc2) ⊔ Vsf2) ⊔ Vwf2) with
            (((map_fold view_join_total Vp2 (delete e sarc2) ⊔ map_fold view_join_total Vp2 warc2) ⊔ Vsf2) ⊔ Vwf2 ⊔ ainfo1.1.1.1.2) in LeVbs2Vbw2 by solve_lat.
          have LE' : (Vbs2 ⊔ Vbw2) ⊔ V2 ⊑ (((map_fold view_join_total Vp2 (delete e sarc2) ⊔ map_fold view_join_total Vp2 warc2) ⊔ Vsf2) ⊔ Vwf2) ⊔ V2.
          { clear -LeVbs2Vbw2 LE. solve_lat. } clear -LE' LeVs2Vm2 LeV2Vm2. solve_lat.
        + solve_lat.
        + unfold SeenUpgrade. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H. inversion H. subst eV1. done.
          * rewrite lookup_app_1_ne in H; [|done]. by eapply SeenUpgrade2.
        + unfold SeenDowngrade. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H. inversion H. subst eV1. done.
          * rewrite lookup_app_1_ne in H; [|done]. apply SeenDowngrade2 in H. destruct (eV1.(type)); try done. des; [by left;set_solver +H|].
            destruct (decide (e' = e)) as [->|NEQ'].
            -- rewrite Hsarc2e in H. inversion H. subst ainfo0. left. set_solver +H0 SubainfoM.
            -- right. exists e',ainfo0. rewrite lookup_delete_ne; [|done]. done.
        + unfold SeenUnlock. intros. apply SeenUnlock2 in H. des; [by left;set_solver +H|]. destruct (decide (e' = e)) as [->|NEQ].
          * rewrite Hsarc2e in H. inversion H. subst ainfo0. left. set_solver +H0 SubainfoMw.
          * right. exists e',ainfo0. rewrite lookup_delete_ne; [|done]. done.
        + unfold ArcsSeen. intros. rewrite lookup_delete_Some in H. des. by eapply LEsarc2.
        + rewrite /StlistValid Forall_app Forall_singleton. split; [done|]. intros. simpl in H.
          apply elem_of_dom_2 in Hwarc2e0. rewrite DOMwarc2 in Hwarc2e0. done.
        + rewrite decide_False; [done|]. rewrite DOMsarc2. lia. }

    iModIntro. wp_pures. rewrite bool_decide_false; [|lia]. wp_pures. by iApply "HΦ".
Qed.

Lemma drop_fake_spec :
  drop_fake_spec' code.drop_weak ArcInv FakeArc.
Proof.
  intros N DISJ l tid γg M V0 P1 P2. iIntros "#⊒V0 FArc HP2" (Φ) "AU".
  iDestruct "FArc" as (??????????) "(%&%&%&%&%&%&%&%&%&%&%& #HN & #AInv & #⊒M & #⊒Ms & #⊒Mw & #e0✓eV0 & #e✓eV & #⊒ainfo & Hγb & e0↪ainfo &
    Hγul & Hγd & (%Hainfo2 & %eM & %eV0EV & %eVEV & %SubainfoM & %SubainfoMw))".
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
  iCombine "⊒M ⊒Ms ⊒Mw ⊒ainfo ⊒Mw' ⊒Ms' AU HP2" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0'") as (V0'')
    "(#⊒V0'' & %LeV0'V0'' & (#⊒M@V0'' & #⊒Ms@V0'' & #⊒Mw@V0'' & #⊒ainfo@V0'' & #⊒Mw'@V0'' & #⊒Ms'@V0'' & AU@V0'' & HP2@V0''))".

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
  iDestruct (weak_counter_load_valid with "Mw●1 Hγwa1 [] MAXew1 ew1✓eVw1 ewf1✓eVwf1 e0↪ainfo Hnsf1 Hty1") as %GEzw1'.
  { by rewrite omo_insert_r_write_op. } { by rewrite omo_insert_r_write_op. } { by rewrite eVw1EV. } { by rewrite eVwf1EV. } { done. }
  { done. } { done. } { set_solver +SubainfoMw SubMwMw'. } { rewrite omo_insert_r_write_op. iFrame "AllWeaks1". }
  have NEQzw1 : zw1 ≠ (-1)%Z by lia.

  set ainfo1 := (ainfo.1.1.1.1, ainfo.1.1.1.2 ⊔ V1, ainfo.1.1.2, ainfo.1.2, cas_only).
  set warc1' := <[0 := ainfo1]> (delete 0 warc1).
  iDestruct (ghost_map_lookup with "Hγwa1 e0↪ainfo") as %Hwarc1e0.
  iMod (ghost_map_delete with "Hγwa1 e0↪ainfo") as "Hγwa1".
  iMod (ghost_map_insert 0 ainfo1 with "Hγwa1") as "[Hγwa1 e0↪ainfo1]"; [by apply lookup_delete|].

  iMod ("Hclose" with "[-AU@V0'' Hγb e0↪ainfo1 M⊢Mw' M⊢Ms' Hγul Hγd HP2@V0'']") as "_".
  { repeat iExists _. iFrame "HN M●1 Ms●1 Mw●1 Hγb1 Hγsa1 Hγwa1 Hγm1". rewrite omo_insert_r_write_op.
    iNext. repeat iExists _. apply (dom_same _ _ _ ainfo1) in Hwarc1e0 as EQdom. rewrite -EQdom.
    iFrame "AllEvents1 AllStrongs1 AllWeaks1 omos↦1 omow↦1 Hγu1 Hγd1 Hγl1 Hγul1 AllLocks1 Hnsf1 Hty1".
    iFrame "esf1✓eVsf1 ewf1✓eVwf1 ⊒upds1@Vwf1 ⊒ulcks1@Vwf1 ⊒stf1s@Vsf1 ⊒stf1w@Vwf1". iSplitL.
    - by rewrite lookup_insert.
    - iPureIntro. eapply (warc_update_1 _ _ _ ainfo1) in Hwarc1e0 as H; try done; [|solve_lat].
      eapply (warc_update_2 _ _ _ ainfo1) in Hwarc1e0 as H0; try done. clear eVEV. des. split_and!; try done.
      + rewrite H0. replace (Vbs1 ⊔ (Vbw1 ⊔ V1)) with ((Vbs1 ⊔ Vbw1) ⊔ V1) by solve_lat. clear -LeVbs1Vbw1. solve_lat.
      + rewrite H0. destruct (decide (nsf1 = 0)); [|done]. solve_lat. }

  iModIntro. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (casʳᵉˡ(_,_,_))%E.
  iApply wp_hist_inv; [done|]. iIntros "#HInv".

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
  iDestruct (OmoSnapOmo_get with "Mw●2") as "#Mw◯2".
  iMod (rel_objectively_intro (⊒∅) tid with "[]") as "#⊒∅"; [by iApply objective_objectively; iApply monPred_in_bot|].

  wp_apply (append_only_loc_cas_general _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅ with "[$Mw●2 $⊒Mw' $omow↦2 $⊒V1]");
    try done; [solve_ndisj|..]; [set_solver +NEQzw1 Subuf2|].
  iIntros (b2 ew2 genw2 vw2 Vw2 V2 mow2' omow2' eVw2 eVwn2)
    "(Pures & #MAXew2 & #ew2✓eVw2 & #ewn2✓eVwn2 & Mw●2 & #⊒V2 & #⊒Mw2@V2 & CASE)".
  iDestruct "Pures" as %(Eqgenw2 & eVw2EV & LeV1V2).
  iDestruct "CASE" as "[(Pures & _ & omow↦2 & _) | [Pures sVw2]]".
  { (* CAS failed, try again *)
    iDestruct "Pures" as %(-> & NEQvw2 & -> & -> & eVwn2EV & eVwn2SYNC).

    set ainfo2 := (ainfo1.1.1.1.1, ainfo1.1.1.1.2 ⊔ V2, ainfo1.1.1.2, ainfo1.1.2, cas_only).
    set warc2' := <[0 := ainfo2]> (delete 0 warc2).
    iDestruct (ghost_map_lookup with "Hγwa2 e0↪ainfo1") as %Hwarc2e0.
    iMod (ghost_map_delete with "Hγwa2 e0↪ainfo1") as "Hγwa2".
    iMod (ghost_map_insert 0 ainfo2 with "Hγwa2") as "[Hγwa2 e0↪ainfo2]"; [by apply lookup_delete|].

    iMod ("Hclose" with "[-Hγb e0↪ainfo2 AU@V0'' Hγul Hγd HP2@V0'']") as "_".
    { repeat iExists _. iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγm2 Hγb2". rewrite omo_insert_r_write_op.
      iNext. repeat iExists _. eapply (dom_same _ _ _ ainfo2) in Hwarc2e0 as EQdom. rewrite -EQdom.
      iFrame "AllEvents2 AllStrongs2 AllWeaks2 omos↦2 omow↦2 Hγu2 Hγd2 Hγl2 Hγul2 AllLocks2 Hnsf2 Hty2".
      iFrame "esf2✓eVsf2 ewf2✓eVwf2 ⊒upds2@Vwf2 ⊒ulcks2@Vwf2 ⊒stf2s@Vsf2 ⊒stf2w@Vwf2". iSplitL.
      - by rewrite lookup_insert.
      - iPureIntro. eapply (warc_update_1 _ _ _ ainfo2) in Hwarc2e0 as H; try done; [|solve_lat].
        eapply (warc_update_2 _ _ _ ainfo2) in Hwarc2e0 as H0; try done. clear eVEV. des. split_and!; try done.
        + rewrite H0. replace (Vbs2 ⊔ (Vbw2 ⊔ V2)) with ((Vbs2 ⊔ Vbw2) ⊔ V2) by solve_lat. clear -LeVbs2Vbw2. solve_lat.
        + destruct (decide (nsf2 = 0)); [|done]. rewrite H0. clear -LeVsf2. solve_lat. }

    iModIntro. wp_if. replace (ainfo.1.1.1.1/2)%Qp with (ainfo2.1.1.1.1/2)%Qp by done.
    iDestruct (view_at_elim with "⊒V0'' AU@V0''") as "AU".
    iDestruct (view_at_elim with "⊒V0'' HP2@V0''") as "HP2".
    iApply ("IH" with "[] [] [] Hγb e0↪ainfo2 Hγul Hγd HP2 AU []"); [done..|].
    subst ainfo2 ainfo1. simpl. replace ((ainfo.1.1.1.2 ⊔ V1) ⊔ V2) with V2; [done|]. solve_lat. }

  (* CAS success, commit [WeakDrop] *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "sVw2" as (Vm2) "((%Hmow2' & %Homow2' & %eVwn2EV & %eVwn2SYNC & %LeVw2Vm2 & %NEqVw2Vm2 & %NLeV2Vw2 & %NEqV1V2 & %LeV2Vm2) &
    #⊒Mw2@Vm2 & omow↦2 & #⊒Vm2 & WCOMMIT)".

  rewrite last_lookup -omo_write_op_length in LASTewf2.
  replace (Init.Nat.pred (length omow2)) with (length omow2 - 1) in LASTewf2 by lia.
  rewrite LASTewf2 in Eqgenw2. inversion Eqgenw2. subst ew2.
  iDestruct (OmoEinfo_agree with "ewf2✓eVwf2 ew2✓eVw2") as %<-.
  rewrite eVwf2EV in eVw2EV. inversion eVw2EV. subst zwf2 Vw2.

  destruct ty2; [|by iDestruct "Hty2" as %[? _]].
  iDestruct "Hty2" as "[_ [%Hzw1 ->]]". subst zw1.
  destruct (decide (size stf2.2.1.1 = 1)) as [EQstf2|NEQstf2].
  - (* This FakeArc is the last one. Commit [WeakDrop 0 true] *)
    set V2' := V2 ⊔ Vm2.
    have LeV0V2' : V0 ⊑ V2' by solve_lat.
    set opId := length E2.
    set M2 : eView := {[opId]} ∪ (M ∪ stf2.1.2 ∪ stf2.2.2).
    set eVop := mkOmoEvent (WeakDrop 0 true) V2' M2.
    set E2' := E2 ++ [eVop].
    set nstf2 : arc_state := (stf2.1, (∅, stf2.2.1.2, stf2.2.2)).

    iDestruct (ghost_map_lookup with "Hγwa2 e0↪ainfo1") as %Hwarc2e0.
    apply size_1_elem_of in EQstf2 as Hstf2. destruct Hstf2 as [x Hstf2]. fold_leibniz.
    rewrite Hstf2 in DOMwarc2. apply dom_singleton_inv_L in DOMwarc2 as [x' Hwarc2].
    rewrite Hwarc2 lookup_singleton_Some in Hwarc2e0. destruct Hwarc2e0 as [-> ->].

    (* Prove that there is no other StrongArc *)
    destruct nsf2; last first.
    { iDestruct "Hnsf2" as "(_ & _ & _ & e0↪ainfo & _)". by iDestruct (ghost_map_elem_valid_2 with "e0↪ainfo1 e0↪ainfo") as %[? _]. }
    symmetry in EQnsf2. apply size_empty_inv in EQnsf2. fold_leibniz.
    rewrite EQnsf2 dom_empty_iff_L in DOMsarc2.

    have LeVp2ainfo1 : Vp2 ⊑ ainfo1.1.1.1.2 by apply (LEwarc2 0); rewrite Hwarc2 lookup_singleton.

    iAssert (|={_,_}=> @{V2'} (OmoAuth γg γs2 (1/2)%Qp E2' (omo_append_w omo2 opId []) (stlist2 ++ [nstf2]) _ ∗
                               ((P2 ∗ l ↦ #0 ∗ (l >> 1) ↦ #0) -∗ Φ #true)))%I with "[M●2 WCOMMIT AU@V0'']" as ">[M●2 HΦ]".
    { iDestruct (view_at_mono_2 _ V2' with "AU@V0''") as "AU@V2'"; [solve_lat|].
      iCombine "M●2 WCOMMIT ⊒stf2s@Vsf2 ⊒stf2w@Vwf2 ⊒M@V0''" as "RES".
      iDestruct (view_at_objective_iff _ V2' with "RES") as "RES@V2'".
      iAssert (@{V2'} ⊒V2')%I with "[-]" as "#⊒V2'@V2'"; [done|].
      iCombine "RES@V2' AU@V2' ⊒V2'@V2'" as "RES".
      rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].

      iIntros "((M●2 & WCOMMIT & #⊒stf2s@Vsf2 & #⊒stf2w@Vwf2 & #⊒M@V0'') & AU & #⊒V2')".
      iDestruct (view_at_mono_2 _ V2' with "⊒M@V0''") as "⊒M@V2'"; [solve_lat|].
      have LeVsf2V2' : Vsf2 ⊑ V2' by rewrite Hwarc2 map_fold_singleton_view_join_total /= in LeVsf2; solve_lat.
      iDestruct (view_at_mono_2 _ V2' with "⊒stf2s@Vsf2") as "⊒stf2s@V2'"; [done|].
      iDestruct (view_at_mono_2 _ V2' with "⊒stf2w@Vwf2") as "⊒stf2w@V2'"; [solve_lat|].
      iDestruct (OmoEview_union_obj with "⊒M@V2' ⊒stf2s@V2'") as "⊒M'@V2'".
      iDestruct (OmoEview_union_obj with "⊒M'@V2' ⊒stf2w@V2'") as "⊒M''@V2'".

      iMod "AU" as (????) "[>M●2' [_ Commit]]".
      iDestruct (OmoAuth_agree with "M●2 M●2'") as %(<- & <- & <- & <-). iCombine "M●2 M●2'" as "M●2".
      iMod (OmoAuth_insert_last with "M●2 ⊒M''@V2' WCOMMIT []") as "(M●2 & #⊒M2@V2' & _ & _ & _ & WCOMMIT)".
      { have ? : step opId eVop stf2 nstf2; [|done]. eapply arc_step_WeakDrop_last; try done; subst eVop; [set_solver-|solve_lat]. }
      iDestruct (OmoHbToken_finish with "M●2") as "[M●2 M●2']".

      iMod ("Commit" $! true V2' γs2 _ _ M2 with "[$⊒V2' $M●2' $WCOMMIT $⊒M2@V2']") as "HΦ".
      { iPureIntro. split_and!; try done; [set_solver-|]. exists (length omo2). rewrite omo_insert_w_append_w; done. }

      iModIntro. iFrame "M●2 HΦ". }

    (* Collect all fractions *)
    rewrite DOMsarc2 map_fold_empty in Hqsa2. rewrite Hqsa2.
    rewrite Hwarc2 map_fold_singleton_frac_sum /frac_sum Qp.add_comm in Hqwa2.
    iCombine "Hγb2 Hγb" as "Hγb2". rewrite -Qp.add_assoc -Qp.div_add_distr Hqwa2 Qp.half_half.
    iMod (ghost_var_update false with "Hγb2") as "Hγb2". rewrite -{13}Qp.half_half.
    iMod (ghost_map_delete with "Hγwa2 e0↪ainfo1") as "Hγwa2".
    have Hwarc2' : delete 0 warc2 = ∅ by rewrite Hwarc2 delete_singleton. rewrite DOMsarc2 Hwarc2'.

    (* Collect all resources *)
    rewrite DOMsarc2 Hwarc2 map_fold_empty map_fold_singleton_view_join_total /view_join_total in LeVbs2Vbw2.
    rewrite Hwarc2 map_fold_singleton_view_join_total /= /view_join_total in LeVsf2.
    have LeVbs2Vbw2V2 : Vbs2 ⊔ Vbw2 ⊑ V2' by solve_lat.
    iDestruct (view_at_mono_2 _ V2' with "omos↦2") as "omos↦2"; [solve_lat|].
    iDestruct (view_at_mono_2 _ V2' with "omow↦2") as "omow↦2"; [solve_lat|].

    iAssert (|={_,_}=> @{V2'} (OmoAuth γes γss (1 / 2) Es2 omos2 mos2 _ ∗
        OmoAuth γew γsw (1 / 2) (Ew2 ++ [eVwn2]) omow2' mow2' _ ∗
        l ↦ #0 ∗ (l >> 1) ↦ #0))%I with "[Ms●2 Mw●2 omos↦2 omow↦2]" as ">(Ms●2 & Mw●2 & ls↦ & lw↦)".
    { iCombine "Ms●2 Mw●2 esf2✓eVsf2 ewn2✓eVwn2 HInv" as "RES".
      iDestruct (view_at_objective_iff _ V2' with "RES") as "RES". iCombine "RES omos↦2 omow↦2" as "RES".
      rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].

      iIntros "((Ms●2 & Mw●2 & #esf2✓eVsf2 & #ewn2✓eVwn2 & #HInv) & omos↦2 & omow↦2)".
      iMod (append_only_loc_to_na with "HInv Ms●2 omos↦2") as (vs es eVs) "(ls↦ & [Ms●2 _] & #es✓eVs & [%Hes %eVsEV])"; [solve_ndisj|].
      iMod (append_only_loc_to_na with "HInv Mw●2 omow↦2") as (vw ew eVw) "(lw↦ & [Mw●2 _] & #ew✓eVw & [%Hew %eVwEV])"; [solve_ndisj|].

      rewrite LASTesf2 in Hes. inversion Hes. subst es.
      iDestruct (OmoEinfo_agree with "esf2✓eVsf2 es✓eVs") as %<-.
      rewrite eVsf2EV in eVsEV. subst vs.

      rewrite Homow2' omo_append_w_write_op last_snoc in Hew. inversion Hew. subst ew.
      iDestruct (OmoEinfo_agree with "ewn2✓eVwn2 ew✓eVw") as %<-.
      rewrite eVwn2EV in eVwEV. subst vw. simpl.
      rewrite Hstf2 size_singleton. replace (Z.of_nat 1 - 1)%Z with 0%Z by lia.

      iModIntro. iFrame "Ms●2 Mw●2 ls↦ lw↦". }

    rewrite !view_at_objective_iff.
    iMod ("Hclose" with "[-HΦ HP2@V0'' ls↦ lw↦]") as "_"; [repeat iExists _; iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγb2 Hγm2"|].

    iModIntro. wp_pures. rewrite bool_decide_true; [|lia].
    wp_apply (wp_acq_fence with "⊒Vm2"); [solve_ndisj|]. iClear "⊒Vm2". iIntros "#⊒Vm2". wp_pures.

    iCombine "⊒V2 ⊒Vm2" as "⊒V2'". rewrite monPred_in_view_op. iCombine "HΦ ls↦ lw↦" as "RES".
    iDestruct (view_at_elim with "⊒V2' RES") as "(HΦ & ls↦ & lw↦)".
    iDestruct (view_at_elim with "⊒V0'' HP2@V0''") as "P2".
    iApply ("HΦ" with "[$P2 $ls↦ $lw↦]").
  - (* This FakeArc is not the last one. Commit [WeakDrop 0 false] *)
    (* Insert [WeakDrop] event right after the latest observation in eView *)
    iDestruct (OmoEview_latest_elem with "⊒M") as (e1) "[MAXe1 %e1IN]".
    iDestruct (OmoAuth_OmoEview with "M●2 ⊒M") as %VALM.
    apply VALM in e1IN as He1.
    eapply lookup_omo_surjective in He1 as Heidx1; [|done]. destruct Heidx1 as [eidx1 Heidx1].
    eapply omo_stlist_length in OMO_GOOD2 as EQlenST2.
    have [st1 Hst1] : is_Some (stlist2 !! (gen_of eidx1)).
    { rewrite lookup_lt_is_Some -EQlenST2. apply lookup_omo_lt_Some in Heidx1. done. }

    iDestruct (OmoAuth_OmoEinfo with "M●2 e0✓eV0") as %HeV0.
    iDestruct (ghost_map_lookup with "Hγwa2 e0↪ainfo1") as %Hwarc2e0.
    have [st0 Hst0] : is_Some (stlist2 !! 0) by rewrite lookup_lt_is_Some -EQlenST2; lia.
    have e0INdom : 0 ∈ dom warc2 by apply elem_of_dom_2 in Hwarc2e0.
    have LEgen0gen1 : 0 ≤ gen_of eidx1 by lia.

    iDestruct (OmoAuth_OmoEinfo with "M●2 e✓eV") as %HeV.
    iDestruct (OmoAuth_OmoEinfo' with "M●2 e✓eV") as %[eidx Heidx].
    iDestruct (big_sepS_elem_of _ _ e with "MAXe1") as "e≤e1"; [done|].
    iDestruct (OmoLe_Le with "M●2 e≤e1") as %LEgengen1; [done|done|].

    have LeV0V2 : V0 ⊑ V2 by solve_lat.
    set opId := length E2.
    set M2 : eView := {[opId]} ∪ M.
    set eVop := mkOmoEvent (WeakDrop 0 false) V2 M2.
    set E2' := E2 ++ [eVop].
    set nst1 : arc_state := (st1.1, (st1.2.1.1 ∖ {[0]}, st1.2.1.2 ⊔ eVop.(sync), st1.2.2 ∪ eVop.(eview))).

    have eV0EV' : eV0.(type) = StrongInit ∨ eV0.(type) = WeakInit ∨ (∃ e', eV0.(type) = WeakClone e') ∨ eV0.(type) = Downgrade by left.
    rewrite -lookup_omo_wr_event in HInitWrite2.
    specialize (weak_arc_persist _ _ _ _ _ _ (dom sarc2) (dom warc2) OMO_GOOD2 HInitWrite2 HeV0 eV0EV' e0INdom VALsarcwarc2) as Hstlist2.
    clear eV0EV'. rewrite lookup_omo_wr_event in HInitWrite2.
    iDestruct (OmoUB_into_gen with "M●2 MAXe1") as %MAXe1; [done|].
    iAssert (∀ i sti, ⌜ stlist2 !! i = Some sti → gen_of eidx1 ≤ i → {[0]} ⊂ sti.2.1.1 ⌝)%I with "[-]" as %SSub.
    { iIntros (i sti) "%Hsti %LEi".
      apply Hstlist2 in Hsti as e0INsti; [|simpl;lia].
      have Sub : {[0]} ⊆ sti.2.1.1 by clear -e0INsti; set_solver.
      destruct (decide (sti.2.1.1 = {[0]})) as [EQ|NEQ]; [|iPureIntro;set_solver +Sub NEQ].

      specialize (weak_state_no_decrease _ _ _ _ _ _ _ _ OMO_GOOD2 Hsti EQ VALsarcwarc2 HInitWrite2 e0INdom) as Hstweak2.
      rewrite last_lookup -EQlenST2 in LASTstf2.
      replace (Init.Nat.pred (length omo2)) with (length omo2 - 1) in LASTstf2 by lia.
      have LECOND : i ≤ length omo2 - 1 by apply lookup_lt_Some in Hsti; rewrite -EQlenST2 in Hsti; lia.
      specialize (Hstweak2 _ _ LECOND LASTstf2). clear eVEV. des.
      - apply (f_equal size) in Hstweak2. rewrite EQ size_singleton in Hstweak2. lia.
      - unfold SeenWeakClone in SeenWeakClone2. eapply SeenWeakClone2 in Hwarc2e0; [|done|done].
        have ekIN : ek ∈ M by set_solver +Hwarc2e0 SubainfoM.
        apply MAXe1 in ekIN as (eidxk & Heidxk & LEgen). rewrite -lookup_omo_wr_event in Hstweak4.
        eapply lookup_omo_inj in Heidxk; [|done|exact Hstweak4]. subst eidxk. simpl in LEgen. lia.
      - destruct nsf2; last first.
        { iDestruct "Hnsf2" as "(_ & _ & _ & e0↪ainfo & _)". by iDestruct (ghost_map_elem_valid_2 with "e0↪ainfo1 e0↪ainfo") as %[? _]. }
        symmetry in EQnsf2. apply size_empty_inv in EQnsf2. fold_leibniz.
        rewrite EQnsf2 dom_empty_iff_L in DOMsarc2. apply SeenDowngrade2 in Hstweak5.
        rewrite Hstweak6 in Hstweak5. des; [|by rewrite DOMsarc2 in Hstweak5].
        iDestruct (ghost_var_agree with "Hγd Hγd2") as %<-.
        have ekIN : ek ∈ M by set_solver +SubainfoM Hstweak5.
        apply MAXe1 in ekIN as (eidxk & Heidxk & LE). rewrite -lookup_omo_wr_event in Hstweak4.
        eapply lookup_omo_inj in Heidxk; [|done|exact Hstweak4]. subst eidxk. simpl in LE. lia. }
    apply SSub in Hst1 as SSubst1; [|done].

    have HNoStrong : ∀ i sti, stlist2 !! i = Some sti → gen_of eidx ≤ i → sti.1.1.1 = ∅.
    { intros. generalize dependent sti. induction H0 as [|i]; intros.
      - destruct eidx; last destruct gen.
        + eapply omo_read_op_step in Heidx as STEP; try done. des;
          inversion STEP; subst; simpl in *; rewrite eVEV in EVENT; try done;
          rewrite NST in STRONG; set_solver +STRONG.
        + rewrite lookup_omo_wr_event HInitWrite2 in Heidx. inversion Heidx. subst e.
          rewrite HeV0 in HeV. inversion HeV. subst eV0. des; rewrite eV0EV in eVEV; done.
        + rewrite lookup_omo_wr_event in Heidx. replace (S gen) with (gen + 1) in H, Heidx by lia. simpl in H.
          have [sti' H'] : is_Some (stlist2 !! gen).
          { rewrite lookup_lt_is_Some. apply lookup_lt_Some in H. lia. }
          eapply omo_write_op_step in H as STEP; try done. des; inversion STEP; subst; simpl in *; rewrite eVEV in EVENT; try done.
      - replace (S i) with (i + 1) in H by lia.
        have [sti' H'] : is_Some (stlist2 !! i) by rewrite lookup_lt_is_Some; apply lookup_lt_Some in H; lia.
        have [ei Hei] : is_Some (omo_write_op omo2 !! (i + 1)%nat).
        { rewrite lookup_lt_is_Some -omo_write_op_length EQlenST2. apply lookup_lt_Some in H. done. }
        rewrite -lookup_omo_wr_event in Hei. eapply lookup_omo_event_valid in Hei as HeVi; [|done].
        destruct HeVi as [eVi HeVi]. rewrite lookup_omo_wr_event in Hei.
        apply IHle in H' as EQsti'. eapply omo_write_op_step in OMO_GOOD2 as STEP; try done.
        inversion STEP; subst; simpl in *; try done.
        + rewrite -!lookup_omo_wr_event in Hei,HInitWrite2. eapply lookup_omo_inj in Hei; [|done|exact HInitWrite2]. inversion Hei. lia.
        + rewrite EQsti' in IDVAL. done.
        + rewrite EQsti' in STRICT. set_solver +STRICT. }

    have STEPop : step opId eVop st1 nst1 by eapply arc_step_WeakDrop; try done; set_solver-.
    have NoWeakClone : ∀ e' eidx' eV', lookup_omo omo2 eidx' = Some e' → E2 !! e' = Some eV' → gen_of eidx1 < gen_of eidx' → eV'.(type) ≠ WeakClone 0.
    { intros. unfold not. intros. unfold SeenWeakClone in SeenWeakClone2. eapply SeenWeakClone2 in Hwarc2e0; [|done..].
      have e'IN : e' ∈ M by set_solver +Hwarc2e0 SubainfoM. apply MAXe1 in e'IN as (eidx'' & Heidx'' & LE).
      eapply lookup_omo_inj in H; [|done|exact Heidx'']. subst eidx''. lia. }
    specialize (weak_arc_delete_gen_good _ _ _ _ _ _ _ _ _ OMO_GOOD2 Hst1 STEPop HInitWrite2 SSub NoWeakClone Alive2) as (stlist2' & Hgengood2 & Hstlist2').

    iDestruct (view_at_elim with "⊒V0'' AU@V0''") as "AU".
    iMod "AU" as (????) "[>M●2' [_ Commit]]".
    iDestruct (OmoAuth_agree with "M●2 M●2'") as %(<- & <- & <- & <-). iCombine "M●2 M●2'" as "M●2".
    iDestruct (OmoSnapStates_get with "M●2") as "#ST◯2".

    iDestruct (view_at_mono_2 _ V2 with "⊒M@V0''") as "⊒M@V2"; [solve_lat|].
    iMod (OmoAuth_insert _ _ _ _ _ _ _ _ _ _ (gen_of eidx1) with "M●2 ⊒M@V2 WCOMMIT []") as (γs2')
      "(M●2 & #⊒M2@V2 & #opId↦ewn2 & #opId✓eVop & WCOMMIT)"; [iPureIntro; split_and!; try done; [by subst eVop|set_solver-]|].
    iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ (length Ew2) ({[length Ew2]} ∪ Mw') with "M●2 [] opId✓eVop") as "[M●2 #opId⊒ewn2]".
    { set_solver-. } { iFrame "⊒Mw2@V2". }

    iMod (SeenPrevStrong_after_weak_event with "M●2 Ms●2 Mw●2 omos↦2 Hγm2 [] M⊢Ms' AllEvents2 AllStrongs2 opId✓eVop opId↦ewn2")
      as "(#SeenPrevStrongopId & [M●2 M●2'] & Ms●2 & Mw●2 & omos↦2 & Hγm2 & M⊢Ms')"; [exact e1IN|done|done|..].
    { iDestruct (view_at_mono_2 _ V2 with "⊒Ms'@V0''") as "⊒Ms'@V2"; [solve_lat|]. iFrame "⊒Ms'@V2". }

    iDestruct (AllStrongs_update with "M●2 Ms●2 Mw●2 omos↦2 AllStrongs2 opId↦ewn2 ST◯2") as "#AllStrongs2'";
      [done|..|done|by apply lookup_omo_lt_Some in Heidx1|]. { intros. eapply Hstlist2' in H; [|done]. rewrite H. done. }

    iMod (ghost_map_delete with "Hγwa2 e0↪ainfo1") as "Hγwa2".
    iCombine "Hγb2 Hγb" as "Hγb2". rewrite -Qp.add_assoc -Qp.div_add_distr.
    iDestruct (ghost_var_agree with "Hγul Hγul2") as %<-. iCombine "Hγul2 Hγul" as "Hγul2".

    iMod ("Commit" $! false V2 γs2' _ _ M2 with "[$⊒V2 $M●2' $WCOMMIT $⊒M2@V2]") as "HΦ".
    { iPureIntro. split_and!; try done; [set_solver-|]. by eexists. }

    iDestruct (OmoAuth_wf with "M●2") as %[OMO_GOOD2' _].
    eapply weak_arc_delete_new_state in OMO_GOOD2 as Hnstf2'; [|exact OMO_GOOD2'|done..]. destruct Hnstf2' as (nstf2 & Hnstf2 & Hnstf2').
    set upds2' := upds2 ∪ ainfo1.1.1.2.
    iMod (ghost_var_update upds2' with "Hγu2") as "Hγu2".

    iMod ("Hclose" with "[-HΦ]") as "_".
    { repeat iExists _. iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγb2 Hγm2".
      iNext. do 4 iExists _. iExists nstf2. repeat iExists _. iCombine "⊒upds2@Vwf2 ⊒ulcks2@Vwf2 ⊒stf2w@Vwf2" as "RES".
      iDestruct (view_at_mono_2 _ Vm2 with "RES") as "(⊒upds2@Vm2 & ⊒ulcks2@Vm2 & ⊒stf2w@Vm2)"; [solve_lat|].
      iFrame "AllStrongs2' omos↦2 omow↦2 Hγu2 Hγd2 Hγl2 Hγul2 Hnsf2 esf2✓eVsf2 ewn2✓eVwn2 ⊒ulcks2@Vm2".
      iDestruct (view_at_mono_2 _ Vm2 with "⊒M2@V2") as "⊒M2@Vm2"; [done|].
      iDestruct (view_at_mono_2 _ Vm2 with "HP2@V0''") as "HP2@Vm2"; [solve_lat|].
      iDestruct (OmoEview_union_obj with "⊒stf2w@Vm2 ⊒M2@Vm2") as "⊒nstf2w@Vm2".
      iDestruct (OmoEview_union_obj with "⊒upds2@Vm2 ⊒M2@Vm2") as "⊒upds2'@Vm2".
      iDestruct (OmoEview_nonempty_obj with "⊒upds2@Vm2") as %Nupds2.
      iDestruct (OmoEview_mono_obj _ _ upds2' with "⊒upds2'@Vm2") as "⊒upds2''@Vm2"; [set_solver +SubainfoM|set_solver +Nupds2|].
      rewrite Hnstf2' lookup_delete /=. iFrame "HP2@Vm2 ⊒upds2''@Vm2 ⊒stf2s@Vsf2 ⊒nstf2w@Vm2". iSplit; last iSplit; last iSplit; last iSplit.
      - iApply big_sepL_snoc. iFrame "AllEvents2 SeenPrevStrongopId".
      - rewrite Homow2' omo_append_w_write_op. iApply big_sepL_snoc. iSplit.
        + iApply big_sepL_forall. iIntros "%i %ew %Hew".
          iDestruct (big_sepL_lookup with "AllWeaks2") as (eVw zw) "(ew✓eVw & [%eVwEV %GEzw] & Hi)"; [exact Hew|].
          rewrite dom_delete_L. iExists eVw,zw. iFrame "ew✓eVw". iSplit; [done|]. destruct i; [done|].
          iDestruct "Hi" as (????) "(Mw◯ & ew'✓eVw' & Pures & CASE)". repeat iExists _. iFrame "Mw◯ ew'✓eVw' Pures".
          iDestruct "CASE" as "[CASE|[CASE|[CASE|CASE]]]"; [|by iRight;iLeft|by iRight;iRight;iLeft|by iRight;iRight;iRight].
          iLeft. iDestruct "CASE" as (e' eV') "(e'↦ew & e'✓eV' & e'⊒ew & %)". repeat iExists _. iFrame "e'↦ew e'✓eV' e'⊒ew".
          iPureIntro. clear eVEV. des; split_and!; try done; [by left|].
          right. exists e'0. split; [done|]. intros. apply H2. des. split; [done|]. set_solver +H4.
        + rewrite dom_delete_L. iExists eVwn2,(size stf2.2.1.1 - 1)%Z. iFrame "ewn2✓eVwn2". iSplit.
          { iPureIntro. rewrite eVwn2EV. split; [|lia]. simpl. done. }
          rewrite -omo_write_op_length. destruct (length omow2) eqn:Hlen; [done|]. rewrite -Hlen. rewrite -Hlen in LASTewf2. clear Hlen n.
          iExists omow2,ewf2,eVwf2,(size stf2.2.1.1). iFrame "Mw◯2 ewf2✓eVwf2". iSplit; [by rewrite eVwf2EV|].
          iRight. iLeft. iPureIntro. split; try done.
      - rewrite Homow2' omo_append_w_write_op. iApply big_sepL_snoc. iFrame "AllLocks2".
        iExists eVwn2,(size stf2.2.1.1 - 1)%Z. iFrame "ewn2✓eVwn2". iPureIntro.
        rewrite eVwn2EV. split; [done|]. intros. lia.
      - iSplit; [|done]. iLeft. iExists opId. iFrame "opId⊒ewn2".
      - rewrite Homow2' omo_append_w_write_op last_snoc size_difference; last first.
        { apply elem_of_dom_2 in Hwarc2e0. rewrite DOMwarc2 in Hwarc2e0. set_solver +Hwarc2e0. }
        rewrite size_singleton eVwn2EV Hnstf2 Hnstf2' dom_delete_L DOMwarc2 /ArcAlive Forall_app Forall_singleton /=.
        replace (Z.of_nat (size stf2.2.1.1) - 1)%Z with (Z.of_nat (size stf2.2.1.1 - 1)) by lia.
        iPureIntro. split_and!; try done.
        + rewrite Qp.add_comm map_fold_init_frac_op. rewrite (map_fold_delete_L _ _ 0 ainfo1) in Hqwa2; [|by apply frac_sum_wf|done].
          rewrite {1}/frac_sum /= in Hqwa2. done.
        + unfold ArcsValid. intros. apply VALsarc2 in H. rewrite app_length /=. lia.
        + unfold ArcsValid. rewrite -DOMwarc2. intros. have e0IN : e0 ∈ dom warc2 by set_solver +H.
          apply VALwarc2 in e0IN. rewrite app_length /=. lia.
        + unfold ArcsValid2. rewrite -DOMwarc2. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H. inversion H. subst eV1. simpl. set_solver-.
          * rewrite lookup_app_1_ne in H; [|done]. apply VALsarcwarc2 in H. destruct (eV1.(type)); try done. set_solver +H.
        + unfold SeenClone. intros. destruct (decide (e' = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H0. inversion H0. subst eV1. done.
          * rewrite lookup_app_1_ne in H0; [|done]. eapply SeenClone2; try done.
        + unfold SeenWeakClone. intros. destruct (decide (e' = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H0. inversion H0. subst eV1. done.
          * rewrite lookup_app_1_ne in H0; [|done]. rewrite lookup_delete_Some in H. destruct H as [H H']. eapply SeenWeakClone2; try done.
        + rewrite omo_insert_w_write_op lookup_app_l; [|rewrite take_length -omo_write_op_length; lia].
          rewrite lookup_take_Some. split; [done|]. lia.
        + apply EventIdValid_update; try done. simpl. apply lookup_lt_Some in HeV0. done.
        + rewrite (map_fold_delete_L _ _ 0 ainfo1 warc2) in LeVbs2Vbw2; [|solve_lat|done].
          replace (Vbs2 ⊔ (Vbw2 ⊔ V2)) with ((Vbs2 ⊔ Vbw2) ⊔ V2) by solve_lat.
          replace (((map_fold view_join_total Vp2 sarc2 ⊔ view_join_total 0 ainfo1 (map_fold view_join_total Vp2 (delete 0 warc2))) ⊔ Vsf2) ⊔ Vwf2) with
            (((map_fold view_join_total Vp2 sarc2 ⊔ map_fold view_join_total Vp2 (delete 0 warc2)) ⊔ Vsf2) ⊔ Vwf2 ⊔ V1) in LeVbs2Vbw2 by solve_lat.
          clear -LeVbs2Vbw2 LeVw2Vm2 LeV2Vm2 LeV1V2. solve_lat.
        + solve_lat.
        + unfold SeenUpgrade. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H. inversion H. subst eV1. done.
          * rewrite lookup_app_1_ne in H; [|done]. apply SeenUpgrade2 in H. destruct (eV1.(type)); try done.
            clear eVEV. des; [by left;set_solver +H|]. destruct (decide (e' = 0)) as [->|NEQ'].
            -- rewrite Hwarc2e0 in H. inversion H. subst ainfo0. left. set_solver +H0.
            -- right. exists e',ainfo0. rewrite lookup_delete_ne; [|done]. done.
        + unfold SeenDowngrade. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H. inversion H. subst eV1. done.
          * rewrite lookup_app_1_ne in H; [|done]. eapply SeenDowngrade2; try done.
        + unfold ArcsSeen. intros. rewrite lookup_delete_Some in H. destruct H as [H H']. eapply LEwarc2; try done.
        + rewrite /StlistValid Forall_app Forall_cons. rewrite /StlistValid Forall_lookup in VALstlist2. split_and!.
          * rewrite Forall_lookup. intros. rewrite lookup_take_Some in H. destruct H as [H _]. eapply VALstlist2; try done.
          * intros. simpl in *. eapply HNoStrong; try done.
          * rewrite Forall_lookup. intros.
            have [x' H'] : is_Some (stlist2 !! (gen_of eidx1 + 1 + i)).
            { eapply interp_omo_length in Hgengood2 as Hlen. inversion Hlen.
              rewrite drop_length in H2. rewrite lookup_lt_is_Some. apply lookup_lt_Some in H. lia. }
            specialize (Hstlist2' _ _ _ H' H). subst x. simpl in *. eapply HNoStrong; try done. lia.
        + destruct (decide (nsf2 = 0)); [|done]. rewrite (map_fold_delete_L _ _ 0 ainfo1) in LeVsf2; [|solve_lat|done].
          have LeainfoV1 : ainfo.1.1.1.2 ⊑ V1; [|solve_lat]. clear -LeV0'V0'' LeV0''V1. solve_lat. }

    iModIntro. wp_pures. rewrite bool_decide_false; [|lia]. wp_pures. by iApply "HΦ".
Qed.

Lemma drop_weak_spec :
  drop_weak_spec' code.drop_weak ArcInv WeakArc.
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
  iCombine "⊒M ⊒Ms ⊒Mw ⊒ainfo ⊒Mw' ⊒Ms' HeP2 AU" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0'") as (V0'')
    "(#⊒V0'' & %LeV0'V0'' & (#⊒M@V0'' & #⊒Ms@V0'' & #⊒Mw@V0'' & #⊒ainfo@V0'' & #⊒Mw'@V0'' & #⊒Ms'@V0'' & HeP2@V0'' & AU@V0''))".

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

  iMod ("Hclose" with "[-AU@V0'' Hγb e↪ainfo1 M⊢Mw' M⊢Ms' Hγul HeP2@V0'']") as "_".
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

  iModIntro. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (casʳᵉˡ(_,_,_))%E.
  iApply wp_hist_inv; [done|]. iIntros "#HInv".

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
  iDestruct (OmoSnapOmo_get with "Mw●2") as "#Mw◯2".
  iMod (rel_objectively_intro (⊒∅) tid with "[]") as "#⊒∅"; [by iApply objective_objectively; iApply monPred_in_bot|].

  wp_apply (append_only_loc_cas_general _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅ with "[$Mw●2 $⊒Mw' $omow↦2 $⊒V1]");
    try done; [solve_ndisj|..]; [set_solver +NEQzw1 Subuf2|].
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

    iMod ("Hclose" with "[-Hγb e↪ainfo2 AU@V0'' Hγul HeP2@V0'']") as "_".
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
    iDestruct (view_at_elim with "⊒V0'' AU@V0''") as "AU".
    iDestruct (view_at_elim with "⊒V0'' HeP2@V0''") as "HeP2".
    iApply ("IH" with "[] [] [] Hγb e↪ainfo2 Hγul HeP2 AU []"); [done..|].
    subst ainfo2 ainfo1. simpl. replace ((ainfo.1.1.1.2 ⊔ V1) ⊔ V2) with V2; [done|]. solve_lat. }

  (* CAS success, commit [WeakDrop] *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "sVw2" as (Vm2) "((%Hmow2' & %Homow2' & %eVwn2EV & %eVwn2SYNC & %LeVw2Vm2 & %NEqVw2Vm2 & %NLeV2Vw2 & %NEqV1V2 & %LeV2Vm2) &
    #⊒Mw2@Vm2 & omow↦2 & #⊒Vm2 & WCOMMIT)".

  rewrite last_lookup -omo_write_op_length in LASTewf2.
  replace (Init.Nat.pred (length omow2)) with (length omow2 - 1) in LASTewf2 by lia.
  rewrite LASTewf2 in Eqgenw2. inversion Eqgenw2. subst ew2.
  iDestruct (OmoEinfo_agree with "ewf2✓eVwf2 ew2✓eVw2") as %<-.
  rewrite eVwf2EV in eVw2EV. inversion eVw2EV. subst zwf2 Vw2.

  destruct ty2; [|by iDestruct "Hty2" as %[? _]].
  iDestruct "Hty2" as "[_ [%Hzw1 ->]]". subst zw1.
  destruct (decide (size stf2.2.1.1 = 1)) as [EQstf2|NEQstf2].
  - (* This WeakArc is the last one. Commit [WeakDrop e true] *)
    set V2' := V2 ⊔ Vm2.
    have LeV0V2' : V0 ⊑ V2' by solve_lat.
    set opId := length E2.
    set M2 : eView := {[opId]} ∪ (M ∪ stf2.1.2 ∪ stf2.2.2).
    set eVop := mkOmoEvent (WeakDrop e true) V2' M2.
    set E2' := E2 ++ [eVop].
    set nstf2 : arc_state := (stf2.1, (∅, stf2.2.1.2, stf2.2.2)).

    iDestruct (ghost_map_lookup with "Hγwa2 e↪ainfo1") as %Hwarc2e.
    apply size_1_elem_of in EQstf2 as Hstf2. destruct Hstf2 as [x Hstf2]. fold_leibniz.
    rewrite Hstf2 in DOMwarc2. apply dom_singleton_inv_L in DOMwarc2 as [x' Hwarc2].
    rewrite Hwarc2 lookup_singleton_Some in Hwarc2e. destruct Hwarc2e as [-> ->].

    (* Prove that there is no other StrongArc *)
    destruct nsf2; last first.
    { iDestruct "Hnsf2" as "(_ & _ & _ & e0↪ainfo & _)". iDestruct (ghost_map_lookup with "Hγwa2 e0↪ainfo") as %Hwarc2e0.
      rewrite Hwarc2 lookup_singleton_Some in Hwarc2e0. destruct Hwarc2e0 as [-> _].
      by iDestruct (ghost_map_elem_valid_2 with "e↪ainfo1 e0↪ainfo") as %[? _]. }
    symmetry in EQnsf2. apply size_empty_inv in EQnsf2. fold_leibniz.
    rewrite EQnsf2 dom_empty_iff_L in DOMsarc2.

    have LeVp2ainfo1 : Vp2 ⊑ ainfo1.1.1.1.2 by apply (LEwarc2 e); rewrite Hwarc2 lookup_singleton.

    iAssert (|={_,_}=> @{V2'} (OmoAuth γg γs2 (1/2)%Qp E2' (omo_append_w omo2 opId []) (stlist2 ++ [nstf2]) _ ∗
                               ((P2 ∗ l ↦ #0 ∗ (l >> 1) ↦ #0) -∗ Φ #true)))%I with "[M●2 WCOMMIT AU@V0'']" as ">[M●2 HΦ]".
    { iDestruct (view_at_mono_2 _ V2' with "AU@V0''") as "AU@V2'"; [solve_lat|].
      iCombine "M●2 WCOMMIT ⊒stf2s@Vsf2 ⊒stf2w@Vwf2 ⊒M@V0''" as "RES".
      iDestruct (view_at_objective_iff _ V2' with "RES") as "RES@V2'".
      iAssert (@{V2'} ⊒V2')%I with "[-]" as "#⊒V2'@V2'"; [done|].
      iCombine "RES@V2' AU@V2' ⊒V2'@V2'" as "RES".
      rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].

      iIntros "((M●2 & WCOMMIT & #⊒stf2s@Vsf2 & #⊒stf2w@Vwf2 & #⊒M@V0'') & AU & #⊒V2')".
      iDestruct (view_at_mono_2 _ V2' with "⊒M@V0''") as "⊒M@V2'"; [solve_lat|].
      have LeVsf2V2' : Vsf2 ⊑ V2' by rewrite Hwarc2 map_fold_singleton_view_join_total /= in LeVsf2; solve_lat.
      iDestruct (view_at_mono_2 _ V2' with "⊒stf2s@Vsf2") as "⊒stf2s@V2'"; [done|].
      iDestruct (view_at_mono_2 _ V2' with "⊒stf2w@Vwf2") as "⊒stf2w@V2'"; [solve_lat|].
      iDestruct (OmoEview_union_obj with "⊒M@V2' ⊒stf2s@V2'") as "⊒M'@V2'".
      iDestruct (OmoEview_union_obj with "⊒M'@V2' ⊒stf2w@V2'") as "⊒M''@V2'".

      iMod "AU" as (????) "[>M●2' [_ Commit]]".
      iDestruct (OmoAuth_agree with "M●2 M●2'") as %(<- & <- & <- & <-). iCombine "M●2 M●2'" as "M●2".
      iMod (OmoAuth_insert_last with "M●2 ⊒M''@V2' WCOMMIT []") as "(M●2 & #⊒M2@V2' & _ & _ & _ & WCOMMIT)".
      { have ? : step opId eVop stf2 nstf2; [|done]. eapply arc_step_WeakDrop_last; try done; subst eVop; [set_solver-|solve_lat]. }
      iDestruct (OmoHbToken_finish with "M●2") as "[M●2 M●2']".

      iMod ("Commit" $! true V2' γs2 _ _ M2 with "[$⊒V2' $M●2' $WCOMMIT $⊒M2@V2']") as "HΦ".
      { iPureIntro. split_and!; try done; [set_solver-|]. exists (length omo2). rewrite omo_insert_w_append_w; done. }

      iModIntro. iFrame "M●2 HΦ". }

    (* Collect all fractions *)
    rewrite DOMsarc2 map_fold_empty in Hqsa2. rewrite Hqsa2.
    rewrite Hwarc2 map_fold_singleton_frac_sum /frac_sum Qp.add_comm in Hqwa2.
    iCombine "Hγb2 Hγb" as "Hγb2". rewrite -Qp.add_assoc -Qp.div_add_distr Hqwa2 Qp.half_half.
    iMod (ghost_var_update false with "Hγb2") as "Hγb2". rewrite -{13}Qp.half_half.
    iMod (ghost_map_delete with "Hγwa2 e↪ainfo1") as "Hγwa2".
    have Hwarc2' : delete e warc2 = ∅ by rewrite Hwarc2 delete_singleton. rewrite DOMsarc2 Hwarc2'.

    (* Collect all resources *)
    iAssert (@{V2'} P2)%I with "[P2 HeP2@V0'']" as "P2@V2'".
    { destruct (decide (e = 0)) as [->|NEQe].
      - iDestruct "HeP2@V0''" as "[HP2@V0'' _]". iApply (view_at_mono with "HP2@V0''"); [solve_lat|]. done.
      - destruct (warc2 !! 0) eqn:Hwarc2e0.
        + rewrite Hwarc2 lookup_singleton_Some in Hwarc2e0. des; done.
        + iApply (view_at_mono with "P2"); [|done]. solve_lat. }

    rewrite DOMsarc2 Hwarc2 map_fold_empty map_fold_singleton_view_join_total /view_join_total in LeVbs2Vbw2.
    rewrite Hwarc2 map_fold_singleton_view_join_total /= /view_join_total in LeVsf2.
    have LeVbs2Vbw2V2 : Vbs2 ⊔ Vbw2 ⊑ V2' by solve_lat.
    iDestruct (view_at_mono_2 _ V2' with "omos↦2") as "omos↦2"; [solve_lat|].
    iDestruct (view_at_mono_2 _ V2' with "omow↦2") as "omow↦2"; [solve_lat|].

    iAssert (|={_,_}=> @{V2'} (OmoAuth γes γss (1 / 2) Es2 omos2 mos2 _ ∗
        OmoAuth γew γsw (1 / 2) (Ew2 ++ [eVwn2]) omow2' mow2' _ ∗
        l ↦ #0 ∗ (l >> 1) ↦ #0))%I with "[Ms●2 Mw●2 omos↦2 omow↦2]" as ">(Ms●2 & Mw●2 & ls↦ & lw↦)".
    { iCombine "Ms●2 Mw●2 esf2✓eVsf2 ewn2✓eVwn2 HInv" as "RES".
      iDestruct (view_at_objective_iff _ V2' with "RES") as "RES". iCombine "RES omos↦2 omow↦2" as "RES".
      rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].

      iIntros "((Ms●2 & Mw●2 & #esf2✓eVsf2 & #ewn2✓eVwn2 & #HInv) & omos↦2 & omow↦2)".
      iMod (append_only_loc_to_na with "HInv Ms●2 omos↦2")
        as (vs es eVs) "(ls↦ & [Ms●2 _] & #es✓eVs & [%Hes %eVsEV])"; [solve_ndisj|].
      iMod (append_only_loc_to_na with "HInv Mw●2 omow↦2")
        as (vw ew eVw) "(lw↦ & [Mw●2 _] & #ew✓eVw & [%Hew %eVwEV])"; [solve_ndisj|].

      rewrite LASTesf2 in Hes. inversion Hes. subst es.
      iDestruct (OmoEinfo_agree with "esf2✓eVsf2 es✓eVs") as %<-.
      rewrite eVsf2EV in eVsEV. subst vs.

      rewrite Homow2' omo_append_w_write_op last_snoc in Hew. inversion Hew. subst ew.
      iDestruct (OmoEinfo_agree with "ewn2✓eVwn2 ew✓eVw") as %<-.
      rewrite eVwn2EV in eVwEV. subst vw. simpl.
      rewrite Hstf2 size_singleton. replace (Z.of_nat 1 - 1)%Z with 0%Z by lia.

      iModIntro. iFrame "Ms●2 Mw●2 ls↦ lw↦". }

    rewrite !view_at_objective_iff.
    iMod ("Hclose" with "[-HΦ P2@V2' ls↦ lw↦]") as "_"; [repeat iExists _; iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγb2 Hγm2"|].

    iModIntro. wp_pures. rewrite bool_decide_true; [|lia].
    wp_apply (wp_acq_fence with "⊒Vm2"); [solve_ndisj|]. iClear "⊒Vm2". iIntros "#⊒Vm2". wp_pures.

    iCombine "⊒V2 ⊒Vm2" as "⊒V2'". rewrite monPred_in_view_op. iCombine "HΦ P2@V2' ls↦ lw↦" as "RES".
    iDestruct (view_at_elim with "⊒V2' RES") as "(HΦ & P2 & ls↦ & lw↦)". iApply ("HΦ" with "[$P2 $ls↦ $lw↦]").
  - (* This WeakArc is not the last one. Commit [WeakDrop e false] *)
    (* Insert [WeakDrop] event right after the latest observation in eView *)
    iDestruct (OmoEview_latest_elem with "⊒M") as (e1) "[MAXe1 %e1IN]".
    iDestruct (OmoAuth_OmoEview with "M●2 ⊒M") as %VALM.
    apply VALM in e1IN as He1.
    eapply lookup_omo_surjective in He1 as Heidx1; [|done]. destruct Heidx1 as [eidx1 Heidx1].
    eapply omo_stlist_length in OMO_GOOD2 as EQlenST2.
    have [st1 Hst1] : is_Some (stlist2 !! (gen_of eidx1)).
    { rewrite lookup_lt_is_Some -EQlenST2. apply lookup_omo_lt_Some in Heidx1. done. }

    iDestruct (OmoAuth_OmoEinfo with "M●2 e✓eV") as %HeV.
    iDestruct (OmoAuth_OmoEinfo' with "M●2 e✓eV") as %[eidx Heidx].
    iDestruct (ghost_map_lookup with "Hγwa2 e↪ainfo1") as %Hwarc2e.
    have [st Hst] : is_Some (stlist2 !! (gen_of eidx)).
    { rewrite lookup_lt_is_Some -EQlenST2. apply lookup_omo_lt_Some in Heidx. done. }
    have eINdom : e ∈ dom warc2 by apply elem_of_dom_2 in Hwarc2e.

    iDestruct (big_sepS_elem_of _ _ e with "MAXe1") as "e≤e1"; [done|].
    iDestruct (OmoLe_Le with "M●2 e≤e1") as %LEgengen1; [done|done|].

    have LeV0V2 : V0 ⊑ V2 by solve_lat.
    set opId := length E2.
    set M2 : eView := {[opId]} ∪ M.
    set eVop := mkOmoEvent (WeakDrop e false) V2 M2.
    set E2' := E2 ++ [eVop].
    set nst1 : arc_state := (st1.1, (st1.2.1.1 ∖ {[e]}, st1.2.1.2 ⊔ eVop.(sync), st1.2.2 ∪ eVop.(eview))).

    specialize (weak_arc_persist _ _ _ _ _ _ (dom sarc2) (dom warc2) OMO_GOOD2 Heidx HeV eVEV eINdom VALsarcwarc2) as Hstlist2.
    iDestruct (OmoUB_into_gen with "M●2 MAXe1") as %MAXe1; [done|].
    iAssert (∀ i sti, ⌜ stlist2 !! i = Some sti → gen_of eidx1 ≤ i → {[e]} ⊂ sti.2.1.1 ⌝)%I with "[-]" as %SSub.
    { iIntros (i sti) "%Hsti %LEi".
      apply Hstlist2 in Hsti as eINsti; [|lia].
      have Sub : {[e]} ⊆ sti.2.1.1 by clear -eINsti; set_solver.
      destruct (decide (sti.2.1.1 = {[e]})) as [EQ|NEQ]; [|iPureIntro;set_solver +Sub NEQ].

      specialize (weak_state_no_decrease _ _ _ _ _ _ _ _ OMO_GOOD2 Hsti EQ VALsarcwarc2 HInitWrite2 eINdom) as Hstweak2.
      rewrite last_lookup -EQlenST2 in LASTstf2.
      replace (Init.Nat.pred (length omo2)) with (length omo2 - 1) in LASTstf2 by lia.
      have LECOND : i ≤ length omo2 - 1.
      { apply lookup_lt_Some in Hsti. rewrite -EQlenST2 in Hsti. lia. }
      specialize (Hstweak2 _ _ LECOND LASTstf2). clear eVEV. des.
      - apply (f_equal size) in Hstweak2. rewrite EQ size_singleton in Hstweak2. lia.
      - unfold SeenWeakClone in SeenWeakClone2. eapply SeenWeakClone2 in Hwarc2e; [|done|done].
        have ekIN : ek ∈ M by set_solver +Hwarc2e SubainfoM.
        apply MAXe1 in ekIN as (eidxk & Heidxk & LEgen). rewrite -lookup_omo_wr_event in Hstweak4.
        eapply lookup_omo_inj in Heidxk; [|done|exact Hstweak4]. subst eidxk. simpl in LEgen. lia.
      - have [stk Hstk] : is_Some (stlist2 !! k) by rewrite lookup_lt_is_Some -EQlenST2; lia.
        iAssert (⌜ stk'.1.1.1 = ∅ ⌝)%I with "[-]" as %EQstk'.
        { destruct (decide (e = 0)) as [->|NEQe].
          - iDestruct "HeP2@V0''" as "[_ %eVWeakInit]". iPureIntro.
            specialize (weak_init_no_strong _ _ _ _ OMO_GOOD2 HInitWrite2 HeV eVWeakInit) as NSTRONG.
            eapply NSTRONG. done.
          - iPureIntro. rewrite /StlistValid Forall_lookup in VALstlist2. eapply VALstlist2; try done.
            rewrite -Hstweak3 EQ. set_solver +NEQe. }
        exfalso. replace k with ((k - 1) + 1) in Hstweak4,Hstk by lia.
        eapply omo_write_op_step in OMO_GOOD2 as STEP; try done.
        inversion STEP; subst; simpl in *; rewrite Hstweak6 in EVENT; try done. }
    apply SSub in Hst1 as SSubst1; [|done].

    have STEPop : step opId eVop st1 nst1 by eapply arc_step_WeakDrop; try done; set_solver-.
    have NoWeakClone : ∀ e' eidx' eV',
      lookup_omo omo2 eidx' = Some e' → E2 !! e' = Some eV' → gen_of eidx1 < gen_of eidx' → eV'.(type) ≠ WeakClone e.
    { intros. unfold not. intros. unfold SeenWeakClone in SeenWeakClone2. eapply SeenWeakClone2 in Hwarc2e; [|done..].
      have e'IN : e' ∈ M by set_solver +Hwarc2e SubainfoM. apply MAXe1 in e'IN as (eidx'' & Heidx'' & LE).
      eapply lookup_omo_inj in H; [|done|exact Heidx'']. subst eidx''. lia. }
    specialize (weak_arc_delete_gen_good _ _ _ _ _ _ _ _ _ OMO_GOOD2 Hst1 STEPop HInitWrite2 SSub NoWeakClone Alive2)
      as (stlist2' & Hgengood2 & Hstlist2').

    iDestruct (view_at_elim with "⊒V0'' AU@V0''") as "AU".
    iMod "AU" as (????) "[>M●2' [_ Commit]]".
    iDestruct (OmoAuth_agree with "M●2 M●2'") as %(<- & <- & <- & <-). iCombine "M●2 M●2'" as "M●2".
    iDestruct (OmoSnapStates_get with "M●2") as "#ST◯2".

    iDestruct (view_at_mono_2 _ V2 with "⊒M@V0''") as "⊒M@V2"; [solve_lat|].
    iMod (OmoAuth_insert _ _ _ _ _ _ _ _ _ _ (gen_of eidx1) with "M●2 ⊒M@V2 WCOMMIT []") as (γs2')
      "(M●2 & #⊒M2@V2 & #opId↦ewn2 & #opId✓eVop & WCOMMIT)"; [iPureIntro; split_and!; try done; [by subst eVop|set_solver-]|].
    iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ (length Ew2) ({[length Ew2]} ∪ Mw') with "M●2 [] opId✓eVop") as "[M●2 #opId⊒ewn2]".
    { set_solver-. } { iFrame "⊒Mw2@V2". }

    iMod (SeenPrevStrong_after_weak_event with "M●2 Ms●2 Mw●2 omos↦2 Hγm2 [] M⊢Ms' AllEvents2 AllStrongs2 opId✓eVop opId↦ewn2")
      as "(#SeenPrevStrongopId & [M●2 M●2'] & Ms●2 & Mw●2 & omos↦2 & Hγm2 & M⊢Ms')"; [exact e1IN|done|done|..].
    { iDestruct (view_at_mono_2 _ V2 with "⊒Ms'@V0''") as "⊒Ms'@V2"; [solve_lat|]. iFrame "⊒Ms'@V2". }

    iDestruct (AllStrongs_update with "M●2 Ms●2 Mw●2 omos↦2 AllStrongs2 opId↦ewn2 ST◯2") as "#AllStrongs2'";
      [done|..|done|by apply lookup_omo_lt_Some in Heidx1|]. { intros. eapply Hstlist2' in H; [|done]. rewrite H. done. }

    iMod (ghost_map_delete with "Hγwa2 e↪ainfo1") as "Hγwa2".
    iCombine "Hγb2 Hγb" as "Hγb2". rewrite -Qp.add_assoc -Qp.div_add_distr.
    iDestruct (ghost_var_agree with "Hγul Hγul2") as %<-. iCombine "Hγul2 Hγul" as "Hγul2".

    iMod ("Commit" $! false V2 γs2' _ _ M2 with "[$⊒V2 $M●2' $WCOMMIT $⊒M2@V2]") as "HΦ".
    { iPureIntro. split_and!; try done; [set_solver-|]. by eexists. }

    iDestruct (OmoAuth_wf with "M●2") as %[OMO_GOOD2' _].
    eapply weak_arc_delete_new_state in OMO_GOOD2 as Hnstf2'; [|exact OMO_GOOD2'|done..].
    destruct Hnstf2' as (nstf2 & Hnstf2 & Hnstf2').
    set upds2' := upds2 ∪ ainfo1.1.1.2.
    iMod (ghost_var_update upds2' with "Hγu2") as "Hγu2".
    iAssert (⌜ if decide (e = 0) then eV.(type) = WeakInit else True ⌝)%I with "[-]" as %HWeakInit.
    { destruct (decide (e = 0)); [|done]. iDestruct "HeP2@V0''" as "[_ %eVWINIT]". done. }

    iMod ("Hclose" with "[-HΦ]") as "_".
    { repeat iExists _. iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγb2 Hγm2".
      iNext. do 4 iExists _. iExists nstf2. repeat iExists _. iCombine "⊒upds2@Vwf2 ⊒ulcks2@Vwf2 ⊒stf2w@Vwf2" as "RES".
      iDestruct (view_at_mono_2 _ Vm2 with "RES") as "(⊒upds2@Vm2 & ⊒ulcks2@Vm2 & ⊒stf2w@Vm2)"; [solve_lat|].
      iFrame "AllStrongs2' omos↦2 omow↦2 Hγu2 Hγd2 Hγl2 Hγul2 Hnsf2 esf2✓eVsf2 ewn2✓eVwn2 ⊒ulcks2@Vm2".
      iDestruct (view_at_mono_2 _ Vm2 with "⊒M2@V2") as "⊒M2@Vm2"; [done|].
      iDestruct (OmoEview_union_obj with "⊒stf2w@Vm2 ⊒M2@Vm2") as "⊒nstf2w@Vm2".
      iDestruct (OmoEview_union_obj with "⊒upds2@Vm2 ⊒M2@Vm2") as "⊒upds2'@Vm2".
      iDestruct (OmoEview_nonempty_obj with "⊒upds2@Vm2") as %Nupds2.
      iDestruct (OmoEview_mono_obj _ _ upds2' with "⊒upds2'@Vm2") as "⊒upds2''@Vm2"; [set_solver +SubainfoM|set_solver +Nupds2|].
      rewrite Hnstf2' /=. iFrame "⊒upds2''@Vm2 ⊒stf2s@Vsf2 ⊒nstf2w@Vm2".
      iSplitR; last iSplitR; last iSplitR; last iSplitL; last iSplit.
      - iApply big_sepL_snoc. iFrame "AllEvents2 SeenPrevStrongopId".
      - rewrite Homow2' omo_append_w_write_op. iApply big_sepL_snoc. iSplit.
        + iApply big_sepL_forall. iIntros "%i %ew %Hew".
          iDestruct (big_sepL_lookup with "AllWeaks2") as (eVw zw) "(ew✓eVw & [%eVwEV %GEzw] & Hi)"; [exact Hew|].
          rewrite dom_delete_L. iExists eVw,zw. iFrame "ew✓eVw". iSplit; [done|]. destruct i; [done|].
          iDestruct "Hi" as (????) "(Mw◯ & ew'✓eVw' & Pures & CASE)". repeat iExists _. iFrame "Mw◯ ew'✓eVw' Pures".
          iDestruct "CASE" as "[CASE|[CASE|[CASE|CASE]]]"; [|by iRight;iLeft|by iRight;iRight;iLeft|by iRight;iRight;iRight].
          iLeft. iDestruct "CASE" as (??) "(e0↦ew & e0✓eV0 & e0⊒ew & %)". repeat iExists _. iFrame "e0↦ew e0✓eV0 e0⊒ew".
          iPureIntro. clear eVEV. des; split_and!; try done; [by left|].
          right. exists e'. split; [done|]. intros. apply H2. des. split; [done|]. set_solver +H4.
        + rewrite dom_delete_L. iExists eVwn2,(size stf2.2.1.1 - 1)%Z. iFrame "ewn2✓eVwn2". iSplit.
          { iPureIntro. rewrite eVwn2EV. split; [|lia]. simpl. done. }
          rewrite -omo_write_op_length. destruct (length omow2) eqn:Hlen; [done|].
          rewrite -Hlen. rewrite -Hlen in LASTewf2. clear Hlen n.
          iExists omow2,ewf2,eVwf2,(size stf2.2.1.1). iFrame "Mw◯2 ewf2✓eVwf2". iSplit; [by rewrite eVwf2EV|].
          iRight. iLeft. iPureIntro. split; try done.
      - rewrite Homow2' omo_append_w_write_op. iApply big_sepL_snoc. iFrame "AllLocks2".
        iExists eVwn2,(size stf2.2.1.1 - 1)%Z. iFrame "ewn2✓eVwn2". iPureIntro.
        rewrite eVwn2EV. split; [done|]. intros. lia.
      - destruct (decide (e = 0)) as [->|NEQe].
        + rewrite lookup_delete. iDestruct "HeP2@V0''" as "[P2@V0'' _]".
          iApply (view_at_mono with "P2@V0''"); [|done]. solve_lat.
        + rewrite lookup_delete_ne; [|done]. destruct (warc2 !! 0); [done|].
          iApply (view_at_mono with "P2"); [|done]. solve_lat.
      - iSplit; [|done]. iLeft. iExists opId. iFrame "opId⊒ewn2".
      - rewrite Homow2' omo_append_w_write_op last_snoc size_difference; last first.
        { apply elem_of_dom_2 in Hwarc2e. rewrite DOMwarc2 in Hwarc2e. set_solver +Hwarc2e. }
        rewrite size_singleton eVwn2EV Hnstf2 Hnstf2' dom_delete_L DOMwarc2 /ArcAlive Forall_app Forall_singleton /=.
        replace (Z.of_nat (size stf2.2.1.1) - 1)%Z with (Z.of_nat (size stf2.2.1.1 - 1)) by lia.
        iPureIntro. split_and!; try done.
        + rewrite Qp.add_comm map_fold_init_frac_op.
          rewrite (map_fold_delete_L _ _ e ainfo1) in Hqwa2; [|by apply frac_sum_wf|done].
          rewrite {1}/frac_sum /= in Hqwa2. done.
        + unfold ArcsValid. intros. apply VALsarc2 in H. rewrite app_length /=. lia.
        + unfold ArcsValid. rewrite -DOMwarc2. intros. have e0IN : e0 ∈ dom warc2 by set_solver +H.
          apply VALwarc2 in e0IN. rewrite app_length /=. lia.
        + unfold ArcsValid2. rewrite -DOMwarc2. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H. inversion H. subst eV0. simpl. set_solver-.
          * rewrite lookup_app_1_ne in H; [|done]. apply VALsarcwarc2 in H.
            destruct (eV0.(type)); try done. set_solver +H.
        + unfold SeenClone. intros. destruct (decide (e' = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H0. inversion H0. subst eV0. done.
          * rewrite lookup_app_1_ne in H0; [|done]. eapply SeenClone2; try done.
        + unfold SeenWeakClone. intros. destruct (decide (e' = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H0. inversion H0. subst eV0. done.
          * rewrite lookup_app_1_ne in H0; [|done]. rewrite lookup_delete_Some in H.
            destruct H as [H H']. eapply SeenWeakClone2; try done.
        + rewrite omo_insert_w_write_op lookup_app_l; [|rewrite take_length -omo_write_op_length; lia].
          rewrite lookup_take_Some. split; [done|]. lia.
        + apply EventIdValid_update; try done. simpl. apply lookup_lt_Some in HeV. done.
        + rewrite (map_fold_delete_L _ _ e ainfo1 warc2) in LeVbs2Vbw2; [|solve_lat|done].
          replace (Vbs2 ⊔ (Vbw2 ⊔ V2)) with ((Vbs2 ⊔ Vbw2) ⊔ V2) by solve_lat.
          replace (((map_fold view_join_total Vp2 sarc2 ⊔ view_join_total e ainfo1 (map_fold view_join_total Vp2 (delete e warc2))) ⊔ Vsf2) ⊔ Vwf2) with
            (((map_fold view_join_total Vp2 sarc2 ⊔ map_fold view_join_total Vp2 (delete e warc2)) ⊔ Vsf2) ⊔ Vwf2 ⊔ V1) in LeVbs2Vbw2 by solve_lat.
          clear -LeVbs2Vbw2 LeVw2Vm2 LeV2Vm2 LeV1V2. solve_lat.
        + solve_lat.
        + unfold SeenUpgrade. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H. inversion H. subst eV0. done.
          * rewrite lookup_app_1_ne in H; [|done]. apply SeenUpgrade2 in H. destruct (eV0.(type)); try done.
            clear eVEV. des; [by left;set_solver +H|]. destruct (decide (e' = e)) as [->|NEQ'].
            -- rewrite Hwarc2e in H. inversion H. subst ainfo0. left. set_solver +H0.
            -- right. exists e',ainfo0. rewrite lookup_delete_ne; [|done]. done.
        + unfold SeenDowngrade. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H. inversion H. subst eV0. done.
          * rewrite lookup_app_1_ne in H; [|done]. eapply SeenDowngrade2; try done.
        + unfold ArcsSeen. intros. rewrite lookup_delete_Some in H. destruct H as [H H']. eapply LEwarc2; try done.
        + rewrite /StlistValid Forall_app Forall_cons. rewrite /StlistValid Forall_lookup in VALstlist2. split_and!.
          * rewrite Forall_lookup. intros. rewrite lookup_take_Some in H.
            destruct H as [H _]. eapply VALstlist2; try done.
          * intros. simpl in *. destruct (decide (e = 0)) as [->|NEQ].
            -- eapply weak_init_no_strong; [exact OMO_GOOD2|..]; try done.
            -- have H' : 0 ∉ st1.2.1.1 by set_solver +H NEQ. eapply VALstlist2; try done.
          * rewrite Forall_lookup. intros.
            have [x' H'] : is_Some (stlist2 !! (gen_of eidx1 + 1 + i)).
            { eapply interp_omo_length in Hgengood2 as Hlen. inversion Hlen.
              rewrite drop_length in H2. rewrite lookup_lt_is_Some. apply lookup_lt_Some in H. lia. }
            specialize (Hstlist2' _ _ _ H' H). subst x. simpl in *. destruct (decide (e = 0)) as [->|NEQ].
            -- eapply weak_init_no_strong; [exact OMO_GOOD2|..]; try done.
            -- apply VALstlist2 in H'; [done|]. set_solver +H0 NEQ.
        + destruct (decide (nsf2 = 0)); [|done]. rewrite (map_fold_delete_L _ _ e ainfo1) in LeVsf2; [|solve_lat|done].
          have LeainfoV1 : ainfo.1.1.1.2 ⊑ V1; [|solve_lat]. clear -LeV0'V0'' LeV0''V1. solve_lat. }

    iModIntro. wp_pures. rewrite bool_decide_false; [|lia]. wp_pures. by iApply "HΦ".
Qed.

End Arc.
