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

Lemma upgrade_spec :
  upgrade_spec' code.upgrade ArcInv StrongArc WeakArc.
Proof.
  intros N DISJ l tid γg M e V0 P1 P2. iIntros "%PasFrac #⊒V0 WArc" (Φ) "AU".
  iDestruct "WArc" as (??????????) "(%&%&%&%&%&%&%& #HN & #AInv & #⊒M & #⊒Ms & #⊒Mw & #e✓eV & #⊒ainfo & Hγb & e↪ainfo & Hγul & HeP2 &
    (%Hainfo2 & %eM & %eVEV & %SubainfoM & %SubainfoMw))".
  iLöb as "IH" forall (ainfo Hainfo2 SubainfoM SubainfoMw) "⊒ainfo". wp_lam. wp_pures. wp_bind (!ʳˡˣ _)%E.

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
  iDestruct (OmoAuth_wf with "M●1") as %[OMO_GOOD1 _]. iDestruct (OmoAuth_omo_nonempty with "M●1") as %Nomo1.
  have NZomo1 : length omo1 ≠ 0 by destruct omo1.
  apply omo_stlist_length in OMO_GOOD1 as EQlenST1.

  wp_apply (append_only_loc_relaxed_read with "[$Ms●1 $⊒Ms' $omos↦1 $⊒V0'']"); [solve_ndisj|].
  iIntros (es1 gens1 vs1 Vs1 V1 eVs1 eVsn1) "(Pures & Ms●1 & RCOMMIT & #MAXes1 & #es1✓eVs1 & #esn1✓eVsn1 & #es1=esn1 & #⊒V1 & _ & #⊒Ms1@V1 & omos↦1)".
  iDestruct "Pures" as %(Hgens1 & eVs1EV & LeV0''V1 & eVsn1EV & eVsn1SYNC).

  iDestruct (big_sepL_lookup with "AllStrongs1") as (e1 st1 eVs1')
    "(e1↦es1 & e1⊒es1 & e1↪st1 & es1✓eVs1' & MONO✓e1 & %eVs1'EV & Hgens1)"; [exact Hgens1|].
  iDestruct (OmoEinfo_agree with "es1✓eVs1 es1✓eVs1'") as %<-.
  rewrite eVs1EV /= in eVs1'EV. subst vs1.

  set ainfo1 := (ainfo.1.1.1.1, ainfo.1.1.1.2 ⊔ V1, ainfo.1.1.2, ainfo.1.2, cas_only).
  set warc1' := <[e := ainfo1]> (delete e warc1).
  iDestruct (ghost_map_lookup with "Hγwa1 e↪ainfo") as %Hwarc1e.
  iMod (ghost_map_delete with "Hγwa1 e↪ainfo") as "Hγwa1".
  iMod (ghost_map_insert e ainfo1 with "Hγwa1") as "[Hγwa1 e↪ainfo1]"; [by apply lookup_delete|].

  destruct (decide (size st1.1.1.1 = 0)) as [EQszst1|NEQszst1].
  { (* Read `0` from strong counter. Commit [UpgradeFail] event *)
    (* The message that we read should be the last one *)
    destruct (decide (gens1 = length omos1 - 1)) as [->|NEQgens1]; last first.
    { have [es1' Hes1'] : is_Some (omo_write_op omos1 !! (S gens1)).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hgens1. rewrite omo_write_op_length in NEQgens1. lia. }
      iDestruct (big_sepL_lookup with "AllStrongs1") as (e1' st1' eVs1')
        "(e1'↦es1' & e1'⊒es1' & e1'↪st1' & es1'✓eVs1' & MONO✓e1' & %eVs1'EV & Hgens1')"; [exact Hes1'|].
      iDestruct "Hgens1'" as (omos e1'' es1'' eV1 eVs1'' st1'')
        "(Ms◯ & e1''↦es1'' & e1''✓eV1 & es1''✓eVs1'' & e1''↪st1'' & e1''<e1' & (%Hes1'' & %eVs1''EV & %NEQszst1'' & _))".
      iDestruct (OmoAuth_OmoSnapOmo with "Ms●1 Ms◯") as %PREFIXomos1.
      replace (S gens1 - 1) with gens1 in Hes1'' by lia. rewrite -lookup_omo_wr_event in Hes1''. eapply omo_prefix_lookup_Some in Hes1''; try done.
      rewrite lookup_omo_wr_event omo_insert_r_write_op Hgens1 in Hes1''. inversion Hes1''. subst es1''.
      iDestruct (OmoCW_agree_2 with "e1↦es1 e1''↦es1''") as %[_ <-]. iDestruct (OmoSnap_agree with "e1↪st1 e1''↪st1''") as %<-. done. }

    replace (length omos1 - 1) with (Init.Nat.pred (length omos1)) in Hgens1 by lia.
    rewrite omo_write_op_length -last_lookup LASTesf1 in Hgens1. inversion Hgens1. subst es1.
    iDestruct (OmoEinfo_agree with "esf1✓eVsf1 es1✓eVs1") as %<-. rewrite eVsf1EV in eVs1EV. inversion eVs1EV. subst nsf1 Vs1.

    have LeV0V1 : V0 ⊑ V1 by solve_lat.
    set opId := length E1.
    set M1 : eView := {[opId]} ∪ M.
    set eVop := mkOmoEvent UpgradeFail V1 M1.

    iMod "AU" as (????) "[>M●1' [_ Commit]]".
    iDestruct (OmoAuth_agree with "M●1 M●1'") as %(<- & <- & <- & <-). iCombine "M●1 M●1'" as "M●1".
    iDestruct (view_at_mono_2 _ V1 with "⊒M@V0''") as "⊒M@V1"; [done|].
    iDestruct (OmoAuth_OmoEview with "M●1 ⊒M") as %VALM.
    have MAXgen : OmoUBgen omo1 M (length omo1 - 1).
    { unfold OmoUBgen. intros. apply VALM in H. eapply lookup_omo_surjective in H as [eidx Heidx]; [|done].
      exists eidx. split; [done|]. apply lookup_omo_lt_Some in Heidx. lia. }
    iMod (OmoAuth_insert_ro_gen with "M●1 ⊒M@V1 RCOMMIT []") as "(M●1 & #⊒M1@V1 & #opId↦esn1 & #opId↪stf1 & #opId✓eVop & RCOMMIT)".
    { rewrite last_lookup -EQlenST1 in LASTstf1. replace (Init.Nat.pred (length omo1)) with (length omo1 - 1) in LASTstf1 by lia.
      have ? : step opId eVop stf1 stf1; [|iPureIntro; split_and!; try done].
      eapply arc_step_UpgradeFail; try done; [set_solver-|]. unfold_leibniz. apply size_empty_inv. fold_leibniz. lia. }
    iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ (length Es1) ({[length Es1]} ∪ Ms') with "M●1 [] opId✓eVop") as "[M●1 #opId⊒esn1]".
    { set_solver-. } { iFrame "⊒Ms1@V1". }
    iDestruct (OmoHbToken_finish with "M●1") as "[M●1 M●1']".
    iDestruct (OmoAuth_OmoCW_l' with "M●1 e1↦es1") as %[eidx1 Heidx1].
    have [es Hes] : is_Some (omo_read_op omo1 !! (length omo1 - 1)%nat) by rewrite lookup_lt_is_Some -omo_read_op_length; lia.
    iDestruct (OmoLe_get _ _ _ _ _ _ eidx1 (ro_event (length omo1 - 1) (length es))  with "M●1") as "#e1≤opId"; [done|..].
    { by rewrite lookup_omo_ro_event omo_insert_r_read_op list_lookup_alter Hes /= lookup_app_1_eq. }
    { apply lookup_omo_lt_Some in Heidx1. simpl in *. rewrite omo_insert_r_length in Heidx1. lia. }

    iMod ("Commit" $! false V1 _ _ _ M1 with "[$⊒V1 $M●1' $RCOMMIT Hγb e↪ainfo1 Hγul HeP2@V0'']") as "HΦ".
    { iSplitL.
      - repeat iExists _. iFrame "HN AInv ⊒M1@V1 ⊒Ms@V0'' ⊒Mw@V0'' e✓eV e↪ainfo1 Hγb Hγul HeP2@V0''". iSplit.
        + iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. clear -LeV0'V0'' LeV0''V1. solve_lat.
        + iPureIntro. split_and!; try done; [set_solver +eM|set_solver +SubainfoM].
      - iPureIntro. split_and!; try done; [set_solver-|]. exists (length omo1 - 1). split; [done|]. lia. }

    iMod ("Hclose" with "[-HΦ]") as "_".
    { repeat iExists _. iFrame "HN M●1 Ms●1 Mw●1 Hγsa1 Hγwa1 Hγm1 Hγb1". rewrite omo_insert_r_write_op.
      iNext. repeat iExists _. eapply (dom_same _ _ _ ainfo1) in Hwarc1e as EQdom. rewrite -EQdom.
      iFrame "AllStrongs1 AllWeaks1 AllLocks1 omos↦1 omow↦1 Hγu1 Hγd1 Hγl1 Hγul1 Hnsf1 esf1✓eVsf1 ewf1✓eVwf1 Hty1 ⊒upds1@Vwf1 ⊒ulcks1@Vwf1".
      iFrame "⊒stf1s@Vsf1 ⊒stf1w@Vwf1". iSplitR; last iSplitL.
      - iApply big_sepL_snoc. iFrame "AllEvents1". iLeft. iExists e1,esf1,(length Es1). iFrame "e1≤opId es1=esn1 e1↦es1 opId⊒esn1". done.
      - destruct (decide (e = 0)) as [->|NEQ]; [by rewrite lookup_insert|].
        rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
      - eapply (warc_update_snoc_1 _ _ _ ainfo1 _ _ eVop sarc1 sarc1) in Hwarc1e as H; try done; [|solve_lat].
        eapply (warc_update_2 _ _ _ ainfo1) in Hwarc1e as H1; try done.
        rewrite omo_insert_r_write_op EQdom. iPureIntro. clear eVEV. des; split_and!; try done.
        + by rewrite /ArcAlive Forall_app Forall_singleton.
        + by eapply EventIdValid_update.
        + rewrite H1. replace ((Vbs1 ⊔ V1) ⊔ Vbw1) with ((Vbs1 ⊔ Vbw1) ⊔ V1) by solve_lat. solve_lat.
        + unfold SeenUpgrade. intros. destruct (decide (e0 = length E1)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H10. inversion H10. subst eV0. done.
          * rewrite lookup_app_1_ne in H10; [|done]. apply SeenUpgrade1 in H10. destruct (eV0.(type)); try done.
            des; [by left|]. right. destruct (decide (e' = e)) as [->|NEQ'].
            -- rewrite Hwarc1e in H10. inversion H10. subst ainfo0. exists e,ainfo1. rewrite lookup_insert. split; [done|]. set_solver +H11.
            -- exists e',ainfo0. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
        + unfold SeenDowngrade. intros. destruct (decide (e0 = length E1)) as [->|NEQ].
          * rewrite lookup_app_1_eq in H10. inversion H10. subst eV0. done.
          * rewrite lookup_app_1_ne in H10; [|done]. by eapply SeenDowngrade1.
        + rewrite H1. destruct (decide (size stf1.1.1.1 = 0)); [|done]. solve_lat. }

    iModIntro. wp_pures. rewrite bool_decide_true; [|lia]. wp_pures. by iApply "HΦ". }

  (* Read nonzero value from strong counter. Proceed *)
  iMod ("Hclose" with "[-Hγb Hγul AU M⊢Mw' M⊢Ms' HeP2@V0'' e↪ainfo1]") as "_".
  { repeat iExists _. iFrame "HN M●1 Ms●1 Mw●1 Hγsa1 Hγwa1 Hγm1 Hγb1". rewrite omo_insert_r_write_op.
    iNext. repeat iExists _. eapply (dom_same _ _ _ ainfo1) in Hwarc1e as EQdom. rewrite -EQdom.
    iFrame "AllEvents1 AllStrongs1 AllWeaks1 AllLocks1 omos↦1 omow↦1 Hγu1 Hγd1 Hγl1 Hγul1 Hnsf1 Hty1 esf1✓eVsf1 ewf1✓eVwf1".
    iFrame "⊒upds1@Vwf1 ⊒ulcks1@Vwf1 ⊒stf1s@Vsf1 ⊒stf1w@Vwf1". iSplitL.
    - destruct (decide (e = 0)) as [->|NEQ]; [by rewrite lookup_insert|].
      rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
    - rewrite EQdom. eapply (warc_update_1 _ _ _ ainfo1) in Hwarc1e as H; try done; [|solve_lat].
      eapply (warc_update_2 _ _ _ ainfo1) in Hwarc1e as H0; try done. clear eVEV. des. iPureIntro. split_and!; try done.
      + rewrite H0. replace ((Vbs1 ⊔ V1) ⊔ Vbw1) with ((Vbs1 ⊔ Vbw1) ⊔ V1) by solve_lat. clear -LeVbs1Vbw1. solve_lat.
      + rewrite H0. destruct (decide (nsf1 = 0)); [|done]. clear -LeVsf1. solve_lat. }

  iModIntro. wp_pures. rewrite bool_decide_false; [|lia]. wp_pures. wp_bind (casʳˡˣ(_,_,_))%E.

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
  iDestruct (OmoSnapOmo_get with "Ms●2") as "#Ms◯2".
  iMod (rel_objectively_intro (⊒∅) tid with "[]") as "#⊒∅"; [by iApply objective_objectively; iApply monPred_in_bot|].

  wp_apply (append_only_loc_cas_only_cas with "[$Ms●2 $⊒Ms' $omos↦2 $⊒V1]"); try done; [solve_ndisj|].
  iIntros (b2 es2 gens2 vs2 Vs2 V2 mos2' omos2' eVs2 eVsn2)
    "(Pures & #MAXes2 & #es2✓eVs2 & #esn2✓eVsn2 & Ms●2 & #⊒V2 & #⊒Ms2@V2 & omos↦2 & CASE)".
  iDestruct "Pures" as %(Eqgens2 & eVs2EV & LeV1V2).
  iDestruct "CASE" as "[(Pures & _ & #es2=esn2 & RCOMMIT) | [Pures sVs2]]".
  { (* CAS failed, try again *)
    iDestruct "Pures" as %(-> & NEQvs2 & -> & Homos2' & eVsn2EV & eVsn2SYNC).

    set ainfo2 := (ainfo1.1.1.1.1, ainfo1.1.1.1.2 ⊔ V2, ainfo1.1.1.2, ainfo1.1.2, cas_only).
    set warc2' := <[e := ainfo2]> (delete e warc2).
    iDestruct (ghost_map_lookup with "Hγwa2 e↪ainfo1") as %Hwarc2e.
    iMod (ghost_map_delete with "Hγwa2 e↪ainfo1") as "Hγwa2".
    iMod (ghost_map_insert e ainfo2 with "Hγwa2") as "[Hγwa2 e↪ainfo2]"; [by apply lookup_delete|].

    iMod ("Hclose" with "[-Hγb Hγul AU e↪ainfo2 HeP2@V0'']") as "_".
    { repeat iExists _. iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγm2 Hγb2". rewrite Homos2' omo_insert_r_write_op.
      iNext. repeat iExists _. eapply (dom_same _ _ _ ainfo2) in Hwarc2e as EQdom. rewrite -EQdom.
      iFrame "AllEvents2 AllStrongs2 AllWeaks2 AllLocks2 omos↦2 omow↦2 Hγu2 Hγd2 Hγl2 Hγul2 Hnsf2 esf2✓eVsf2 ewf2✓eVwf2 Hty2".
      iFrame "⊒upds2@Vwf2 ⊒ulcks2@Vwf2 ⊒stf2s@Vsf2 ⊒stf2w@Vwf2". iSplitL.
      - destruct (decide (e = 0)) as [->|NEQ]; [by rewrite lookup_insert|].
        rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
      - rewrite EQdom. eapply (warc_update_1 _ _ _ ainfo2) in Hwarc2e as H; try done; [|solve_lat].
        eapply (warc_update_2 _ _ _ ainfo2) in Hwarc2e as H0; try done. clear eVEV. des. iPureIntro. split_and!; try done.
        + rewrite H0. replace ((Vbs2 ⊔ V2) ⊔ Vbw2) with ((Vbs2 ⊔ Vbw2) ⊔ V2) by solve_lat. clear -LeVbs2Vbw2. solve_lat.
        + rewrite H0. destruct (decide (nsf2 = 0)); [|done]. clear -LeVsf2. solve_lat. }

    iModIntro. wp_if. iDestruct (view_at_elim with "⊒V0'' HeP2@V0''") as "HeP2".
    iApply ("IH" $! ainfo2 with "[] [] [] Hγb e↪ainfo2 Hγul HeP2 AU"); try done.
    subst ainfo2 ainfo1. simpl. replace ((ainfo.1.1.1.2 ⊔ V1) ⊔ V2) with V2; [done|]. solve_lat. }

  (* CAS success, commit [Upgrade] event *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "sVs2" as (Vm2) "((%Hmos2' & -> & %eVsn2EV & %eVsn2SYNC & %LeVs2Vm2 & %NEqVs2Vm2 & %NLeV2Vs2 & %NEqV1V2 & _) &
    _ & _ & WCOMMIT)".
  replace (length omos2 - 1) with (Init.Nat.pred (length omos2)) in Eqgens2 by lia.
  rewrite omo_write_op_length -last_lookup LASTesf2 in Eqgens2. inversion Eqgens2. subst es2. clear Eqgens2.
  iDestruct (OmoEinfo_agree with "esf2✓eVsf2 es2✓eVs2") as %<-. rewrite eVsf2EV in eVs2EV. inversion eVs2EV. subst nsf2 Vs2.
  have EQsz : size stf2.1.1.1 = S (size stf2.1.1.1 - 1) by lia. rewrite {1}EQsz. clear EQsz.

  have LeV0V2 : V0 ⊑ V2 by solve_lat.
  set opId := length E2.
  set M2 : eView := {[opId]} ∪ M.
  set eVop := mkOmoEvent Upgrade V2 M2.
  set nstf2 : arc_state := ((stf2.1.1.1 ∪ {[opId]}, stf2.1.1.2, stf2.1.2), stf2.2).
  have FRESH : opId ∉ stf2.1.1.1 by unfold not; intros; rewrite -DOMsarc2 in H; apply VALsarc2 in H; lia.

  iMod "AU" as (????) "[>M●2' [_ Commit]]".
  iDestruct (OmoAuth_agree with "M●2 M●2'") as %(<- & <- & <- & <-). iCombine "M●2 M●2'" as "M●2".
  iDestruct (view_at_mono_2 _ V2 with "⊒M@V0''") as "⊒M@V2"; [solve_lat|].
  iMod (OmoAuth_insert_last with "M●2 ⊒M@V2 WCOMMIT []") as "(M●2 & #⊒M2@V2 & #opId↦esn2 & #opId✓eVop & #opId↪nstf2 & WCOMMIT)".
  { have ? : step opId eVop stf2 nstf2; [|done]. eapply arc_step_Upgrade; try done; [set_solver-|].
    unfold not. intros. apply (f_equal size) in H. rewrite size_empty in H. lia. }
  iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ (length Es2) ({[length Es2]} ∪ Ms') with "M●2 [] opId✓eVop") as "[M●2 #opId⊒esn2]".
  { set_solver-. } { iFrame "⊒Ms2@V2". }
  iDestruct (OmoHbToken_finish with "M●2") as "[M●2 M●2']".

  iMod (CWMono_insert_last_last (wr_event (length omo2)) with "Hγm2 M●2 Ms●2 opId↦esn2")
    as "(Hγm2 & #MONO✓opId & M●2 & Ms●2)".
  { by rewrite lookup_omo_wr_event omo_append_w_write_op omo_write_op_length lookup_app_1_eq. }
  { by rewrite omo_append_w_length /= Nat.add_sub. }

  iAssert (AllStrongsInner γg γes γs2 γss γm (length (omo_write_op omos2)) (length Es2))%I with "[-]" as "#NewStrongInner".
  { iExists opId,nstf2,eVsn2. subst nstf2. rewrite eVsn2EV /= size_union; [|set_solver +FRESH].
    rewrite size_singleton. replace (Z.of_nat (size st1.1.1.1) + 1)%Z with (Z.of_nat (size stf2.1.1.1 + 1)) by lia.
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
    rewrite -last_lookup -EQsz eVsf2EV /=. split_and!; try done; [lia|]. left. split; [done|]. right. done. }

  iDestruct (AllEvents_after_strong_write_event with "AllEvents2 M●2 opId↦esn2 opId⊒esn2 MONO✓opId") as "#AllEvents2'"; [done|done|].

  set ainfo2 := (ainfo1.1.1.1.1, ainfo1.1.1.1.2 ⊔ V2, ainfo1.1.1.2 ∪ {[opId]}, ainfo1.1.2, cas_only).
  set ainfo2' := ((qsa2a/2)%Qp, ainfo2.1.1.1.2, ainfo2.1.1.2, ainfo2.1.2, cas_only).
  set warc2' := <[e := ainfo2]> (delete e warc2).
  set sarc2' := <[opId := ainfo2']> sarc2.
  iDestruct (ghost_map_lookup with "Hγwa2 e↪ainfo1") as %Hwarc2e.
  iMod (ghost_map_delete with "Hγwa2 e↪ainfo1") as "Hγwa2".
  iMod (ghost_map_insert e ainfo2 with "Hγwa2") as "[Hγwa2 e↪ainfo2]"; [by rewrite lookup_delete|].
  iMod (ghost_map_insert opId ainfo2' with "Hγsa2") as "[Hγsa2 opId↪ainfo2']".
  { rewrite -not_elem_of_dom. unfold not. intros. apply VALsarc2 in H. lia. }

  (* Take out resources (e.g. P1, ...) from invariant *)
  iDestruct "Hnsf2" as "(P1@Vp2 & RES@Vsf2 & #He0 & e0↪ainfo & Hγb0 & Hγul0 & ->)".
  iDestruct (ghost_map_lookup with "Hγwa2 e0↪ainfo") as %Hwarc2e0.
  have EQqsa2a : (qsa2a = qsa2a/2 + qsa2a/2)%Qp by rewrite -{1}(Qp.mul_div_r qsa2a 2%Qp) Qp.add_diag.
  replace (qsa2/2 + qwa2/2)%Qp with ((qsa2a/2 + qsa2b)/2 + qwa2/2 + qsa2a/2/2)%Qp; last first.
  { rewrite EQqsa2 {3}EQqsa2a !Qp.div_add_distr -(Qp.add_assoc (qsa2a/2/2 + qsa2a/2/2)%Qp _) -(Qp.add_assoc _ (qsa2a/2/2)%Qp).
    rewrite (Qp.add_comm _ (qsa2b/2 + qwa2/2)%Qp) (Qp.add_assoc _ (qsa2b/2 + qwa2/2)%Qp) (Qp.add_assoc _ (qsa2b/2)%Qp). done. }
  iDestruct "P1@Vp2" as "[P1@Vp2 P1'@Vp2]". iDestruct "Hγb2" as "[Hγb2 Hγb']". iDestruct (view_at_mono_2 _ V2 with "P1'@Vp2") as "P1@V2".
  { apply LEwarc2 in Hwarc2e. clear -Hwarc2e LeV0'V0'' LeV0''V1 LeV1V2. solve_lat. }

  iMod ("Commit" $! true V2 _ _ _ M2 with "[$⊒V2 $M●2' $WCOMMIT Hγb Hγb' Hγul HeP2@V0'' e↪ainfo2 opId↪ainfo2' P1@V2]") as "HΦ".
  { iSplitL "Hγb Hγul HeP2@V0'' e↪ainfo2"; last iSplitR; last iSplitL.
    - repeat iExists _. iFrame "HN AInv ⊒M2@V2 ⊒Ms@V0'' ⊒Mw@V0'' e✓eV e↪ainfo2 Hγb Hγul HeP2@V0''". iSplit.
      + iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. clear -LeV0'V0'' LeV0''V1 LeV1V2. solve_lat.
      + iPureIntro. split_and!; try done; [set_solver +eM|set_solver +SubainfoM].
    - iPureIntro. split_and!; try done. set_solver-.
    - iExists (qsa2a/2)%Qp. iFrame "P1@V2". repeat iExists _.
      iFrame "HN AInv ⊒M2@V2 ⊒Ms@V0'' ⊒Mw@V0'' opId✓eVop opId↪ainfo2' Hγb'". iSplit.
      + iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. clear -LeV0'V0'' LeV0''V1 LeV1V2. solve_lat.
      + iPureIntro. split_and!; try done; [set_solver-|by right;right|set_solver +SubainfoM|set_solver +SubainfoMw].
    - iPureIntro. split_and!; try done. by eexists. }

  iMod ("Hclose" with "[-HΦ]") as "_".
  { repeat iExists _. iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγm2 Hγb2". rewrite omo_append_w_write_op.
    iNext. do 4 iExists _. iExists nstf2,_,ewf2,eVsn2,eVwf2,(S (size st1.1.1.1)),_. iExists Vm2,Vwf2. repeat iExists _.
    eapply (dom_same _ _ _ ainfo2) in Hwarc2e as EQdom. rewrite -EQdom. replace (S (size st1.1.1.1)) with (size st1.1.1.1 + 1) by lia.
    iFrame "AllEvents2' AllWeaks2 omos↦2 omow↦2 Hγu2 Hγd2 Hγl2 Hγul2 esn2✓eVsn2 ewf2✓eVwf2 P1@Vp2 RES@Vsf2 e0↪ainfo Hγb0 Hγul0 He0".
    iFrame "⊒upds2@Vwf2 ⊒ulcks2@Vwf2 ⊒stf2s@Vsf2 ⊒stf2w@Vwf2". iSplitR; last iSplitR; last iSplitR; last iSplitL "P2"; last iSplitL.
    - iApply big_sepL_snoc. iFrame "AllStrongs2 NewStrongInner".
    - iApply big_sepL_forall. iIntros "%i %ew %Hew".
      iDestruct (big_sepL_lookup with "AllLocks2") as (eVw zw) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
      iExists eVw,zw. iFrame "ew✓eVw". iPureIntro. split; [done|]. intros. apply COND in H. clear eVEV. des; [by left|]. right.
      exists e0,ainfo0. split; [|done]. rewrite lookup_insert_ne; [done|]. apply elem_of_dom_2, VALsarc2 in H. lia.
    - done.
    - destruct (decide (e = 0)) as [->|NEQ]; [by rewrite lookup_insert|].
      rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
    - destruct ty2.
      + iDestruct "Hty2" as "[[H|[(%e' & %ainfo' & %Hsarc2e' & %ewf2IN)|%ZSZ]] H']"; iFrame "H'"; [iLeft; iFrame "H"|..|lia].
        iRight. iLeft. iExists e',ainfo'. iPureIntro. split; [|done]. rewrite lookup_insert_ne; [done|]. apply elem_of_dom_2, VALsarc2 in Hsarc2e'. lia.
      + iDestruct "Hty2" as %(H1 & H2 & H3 & H4). iPureIntro. split_and!; try done. clear eVEV. des.
        exists e0,ainfo0. split_and!; try done; [set_solver +H3|]. rewrite lookup_insert_ne; [done|]. apply elem_of_dom_2, VALsarc2 in H5. lia.
    - iPureIntro. eapply (warc_update_snoc_1 _ _ _ ainfo2 _ _ eVop sarc2 sarc2) in Hwarc2e as H; try done; [|solve_lat|set_solver-].
      eapply (warc_update_2 _ _ _ ainfo2 V2 Vp2) in Hwarc2e as H1; try done; [|set_solver-].
      rewrite !EQdom !last_snoc eVsn2EV /= size_union; [|set_solver +FRESH]. rewrite size_singleton /=.
      replace (Z.of_nat (size st1.1.1.1) + 1)%Z with (Z.of_nat (size st1.1.1.1 + 1)) by lia.
      clear eVEV. des. split_and!; try done.
      + rewrite map_fold_insert_L; [|by apply frac_sum_wf|]; last first.
        { rewrite -not_elem_of_dom. unfold not. intros. apply VALsarc2 in H10. lia. }
        rewrite {1}/frac_sum /=. rewrite -map_fold_init_frac_op Qp.add_assoc -EQqsa2a -EQqsa2. done.
      + rewrite dom_insert_L. unfold ArcsValid. intros. rewrite app_length /=.
        have [EQe0|e0IN] : e0 = opId ∨ e0 ∈ dom sarc2; [set_solver +H10|subst e0;lia|]. apply VALsarc2 in e0IN. lia.
      + rewrite -EQdom dom_insert_L. unfold ArcsValid2. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H10. inversion H10. subst eV0. done.
        * rewrite lookup_app_1_ne in H10; [|done]. apply VALsarcwarc2 in H10 as H11. destruct (eV0.(type)) eqn:HeV0; try done;
          apply VALeid2 in H10; rewrite HeV0 in H10; (have NEQe2 : e2 ≠ opId by lia); set_solver +H11 NEQe2.
      + unfold SeenClone. intros. destruct (decide (e' = length E2)) as [->|NEQe'].
        * rewrite lookup_app_1_eq in H11. inversion H11. subst eV0. done.
        * rewrite lookup_app_1_ne in H11; [|done]. eapply SeenClone2; try done.
          rewrite lookup_insert_ne in H10; [done|]. apply VALeid2 in H11. rewrite H12 in H11. lia.
      + rewrite omo_append_w_write_op lookup_app_1_ne; [done|]. rewrite -omo_write_op_length. lia.
      + rewrite dom_insert_L DOMsarc2. set_solver-.
      + by rewrite /ArcAlive Forall_app Forall_singleton.
      + by eapply EventIdValid_update.
      + rewrite H1 map_fold_insert_L; [|solve_lat|]; last first.
        { rewrite -not_elem_of_dom. unfold not. intros. apply VALsarc2 in H10. lia. }
        replace ((Vbs2 ⊔ V2) ⊔ Vbw2) with ((Vbs2 ⊔ Vbw2) ⊔ V2) by solve_lat.
        replace (((view_join_total opId ainfo2' (map_fold view_join_total Vp2 sarc2) ⊔ (map_fold view_join_total Vp2 warc2 ⊔ V2)) ⊔ Vm2) ⊔ Vwf2)
          with (((map_fold view_join_total Vp2 sarc2 ⊔ map_fold view_join_total Vp2 warc2) ⊔ Vm2) ⊔ Vwf2 ⊔ V2); [solve_lat|].
        rewrite {3}/view_join_total /=. replace ((ainfo.1.1.1.2 ⊔ V1) ⊔ V2) with V2; clear -LeV0'V0'' LeV0''V1 LeV1V2; solve_lat.
      + solve_lat.
      + unfold SeenUpgrade. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H10. inversion H10. subst eV0. right. exists e,ainfo2. rewrite lookup_insert. split; [done|]. set_solver-.
        * rewrite lookup_app_1_ne in H10; [|done]. apply SeenUpgrade2 in H10. destruct (eV0.(type)); try done. des; [by left|].
          right. destruct (decide (e' = e)) as [->|NEQ'].
          -- rewrite Hwarc2e in H10. inversion H10. subst ainfo0. exists e,ainfo2. rewrite lookup_insert. split; [done|]. set_solver +H11.
          -- exists e',ainfo0. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
      + unfold SeenDowngrade. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H10. inversion H10. subst eV0. done.
        * rewrite lookup_app_1_ne in H10; [|done]. apply SeenDowngrade2 in H10. destruct (eV0.(type)); try done. des; [by left|].
          right. exists e',ainfo0. split; [|done]. rewrite lookup_insert_ne; [done|]. apply elem_of_dom_2, VALsarc2 in H10. lia.
      + unfold SeenUnlock. intros. apply SeenUnlock2 in H10. des; [by left|]. right. exists e',ainfo0. split; [|done].
        rewrite lookup_insert_ne; [done|]. apply elem_of_dom_2, VALsarc2 in H10. lia.
      + unfold ArcsSeen. intros. destruct (decide (e0 = opId)) as [->|NEQ].
        * rewrite lookup_insert in H10. inversion H10. subst ainfo0. apply LEwarc2 in Hwarc2e. solve_lat.
        * rewrite lookup_insert_ne in H10; [|done]. by eapply LEsarc2.
      + rewrite /StlistValid Forall_app Forall_singleton. split; [done|]. intros. subst nstf2. simpl in *.
        apply elem_of_dom_2 in Hwarc2e0. rewrite -EQdom DOMwarc2 in Hwarc2e0. done.
      + rewrite decide_False; [done|]. lia.
      + lia. }

  iModIntro. wp_pures. by iApply "HΦ".
Qed.

Lemma downgrade_spec :
  downgrade_spec' code.downgrade ArcInv StrongArc WeakArc.
Proof.
  intros N DISJ l tid γg M q e V0 P1 P2. iIntros "#⊒V0 SArc" (Φ) "AU".
  iDestruct "SArc" as (??????????) "(%&%&%&%&%&%& #HN & #AInv & #⊒M & #⊒Ms & #⊒Mw & #e✓eV & #⊒ainfo & Hγb & e↪ainfo &
    (-> & %Hainfo2 & %eM & %eVEV & %SubainfoM & %SubainfoMw))".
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
  iCombine "⊒M ⊒Ms ⊒Mw ⊒ainfo ⊒Mw' ⊒Ms'" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0'") as (V0'')
    "(#⊒V0'' & %LeV0'V0'' & (#⊒M@V0'' & #⊒Ms@V0'' & #⊒Mw@V0'' & #⊒ainfo@V0'' & #⊒Mw'@V0'' & #⊒Ms'@V0''))". iClear "RES".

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

  set ainfo1 := (ainfo.1.1.1.1, ainfo.1.1.1.2 ⊔ V1, ainfo.1.1.2, ainfo.1.2, cas_only).
  set sarc1' := <[e := ainfo1]> (delete e sarc1).
  iDestruct (ghost_map_lookup with "Hγsa1 e↪ainfo") as %Hsarc1e.
  iMod (ghost_map_delete with "Hγsa1 e↪ainfo") as "Hγsa1".
  iMod (ghost_map_insert e ainfo1 with "Hγsa1") as "[Hγsa1 e↪ainfo1]"; [by apply lookup_delete|].

  iMod ("Hclose" with "[-AU Hγb e↪ainfo1 M⊢Mw' M⊢Ms']") as "_".
  { repeat iExists _. iFrame "HN M●1 Ms●1 Mw●1 Hγsa1 Hγwa1 Hγm1 Hγb1". rewrite omo_insert_r_write_op.
    iNext. repeat iExists _. iFrame "AllEvents1 AllStrongs1 AllWeaks1 omos↦1 omow↦1 Hγu1 Hγd1 Hγl1
      Hγul1 esf1✓eVsf1 ewf1✓eVwf1 Hnsf1 P2 ⊒upds1@Vwf1 ⊒ulcks1@Vwf1 ⊒stf1s@Vsf1 ⊒stf1w@Vwf1". iSplitR; last iSplitL.
    - iApply big_sepL_forall. iIntros "%i %ew %Hew".
      iDestruct (big_sepL_lookup with "AllLocks1") as (eVw zw) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
      iExists eVw,zw. iFrame "ew✓eVw". iPureIntro. split; [done|]. intros. apply COND in H. clear eVEV. des; [by left|].
      right. destruct (decide (e0 = e)) as [->|NEQ].
      + rewrite Hsarc1e in H. inversion H. subst ainfo0. exists e,ainfo1. rewrite lookup_insert. split; [done|]. set_solver +H0.
      + exists e0,ainfo0. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
    - iApply (append_only_type_condition_update with "Hty1"); try done.
    - iPureIntro. eapply (sarc_update_1 _ _ _ ainfo1) in Hsarc1e as H; try done; [|solve_lat]. clear eVEV.
      eapply (sarc_update_2 _ _ _ ainfo1 _ _ _ _ lcks1 _ ulcks1) in Hsarc1e as H0; try done. des. split_and!; try done.
      rewrite H0. replace (Vbs1 ⊔ (Vbw1 ⊔ V1)) with ((Vbs1 ⊔ Vbw1) ⊔ V1) by solve_lat. clear -LeVbs1Vbw1. solve_lat. }

  iModIntro. wp_pures. destruct (decide (zw1 = (-1)%Z)) as [->|NEQzw1].
  { rewrite bool_decide_true; [|done]. iApply ("IH" $! ainfo1 with "[] [] [] Hγb e↪ainfo1 AU []"); try done.
    replace ainfo1.1.1.1.2 with V1 by solve_lat. iFrame "⊒V1". }
  rewrite bool_decide_false; [|done]. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (casᵃᶜ(_,_,_))%E.

  (* Inv access 2 *)
  iInv "AInv" as "H" "Hclose".
  iDestruct "H" as (?? γs2 ???????) "(%&%&%& %sarc2 & %warc2 & %qsa2 & %qwa2 & %alive2 & %E2 & %Es2 & %Ew2 & %omo2 & %omos2 &
    %omow2 & %stlist2 & %mos2 & %mow2 & %Mono2 & >HN' & >M●2 & >Ms●2 & >Mw●2 & >Hγsa2 & >Hγwa2 & >Hγb2 & >Hγm2 & Alive2)".
  gname_agree with "HN HN'". iClear "HN'".
  iDestruct (ghost_var_agree with "Hγb Hγb2") as %<-.
  iDestruct (OmoAuth_omo_nonempty with "M●2") as %Nomo2.
  have NZomo2 : length omo2 ≠ 0 by destruct omo2.
  iDestruct (OmoAuth_omo_nonempty with "Mw●2") as %Nomow2.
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
    set sarc2' := <[e := ainfo2]> (delete e sarc2).
    iDestruct (ghost_map_lookup with "Hγsa2 e↪ainfo1") as %Hsarc2e.
    iMod (ghost_map_delete with "Hγsa2 e↪ainfo1") as "Hγsa2".
    iMod (ghost_map_insert e ainfo2 with "Hγsa2") as "[Hγsa2 e↪ainfo2]"; [by apply lookup_delete|].

    iMod ("Hclose" with "[-AU Hγb e↪ainfo2 M⊢Mw' M⊢Ms']") as "_".
    { repeat iExists _. iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγm2 Hγb2". rewrite omo_insert_r_write_op.
      iNext. repeat iExists _. iFrame "AllEvents2 AllStrongs2 AllWeaks2 omos↦2 omow↦2 Hγu2 Hγd2 Hγl2 Hγul2 esf2✓eVsf2 ewf2✓eVwf2 Hnsf2 P2 ⊒upds2@Vwf2
        ⊒ulcks2@Vwf2 ⊒stf2s@Vsf2 ⊒stf2w@Vwf2". iSplitR; last iSplitL.
      - iApply big_sepL_forall. iIntros "%i %ew %Hew".
        iDestruct (big_sepL_lookup with "AllLocks2") as (eVw zw) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
        iExists eVw,zw. iFrame "ew✓eVw". iPureIntro. split; [done|].
        intros. apply COND in H. clear eVEV. des; [by left|].
        right. destruct (decide (e0 = e)) as [->|NEQ].
        + rewrite Hsarc2e in H. inversion H. subst ainfo0. exists e,ainfo2. rewrite lookup_insert. split; [done|]. set_solver +H0.
        + exists e0,ainfo0. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
      - iApply (append_only_type_condition_update with "Hty2"); try done.
      - iPureIntro. eapply (sarc_update_1 _ _ _ ainfo2) in Hsarc2e as H; try done; [|solve_lat].
        eapply (sarc_update_2 _ _ _ ainfo2 _ _ _ _ lcks2 _ ulcks2) in Hsarc2e as H0; try done. clear eVEV. des. split_and!; try done.
        rewrite H0. replace (Vbs2 ⊔ (Vbw2 ⊔ V2)) with ((Vbs2 ⊔ Vbw2) ⊔ V2) by solve_lat. clear -LeVbs2Vbw2. solve_lat. }

    iModIntro. wp_if. iApply ("IH" $! ainfo2 with "[] [] [] Hγb e↪ainfo2 AU []"); try done.
    replace ainfo2.1.1.1.2 with V2 by solve_lat. iFrame "⊒V2". }

  (* CAS success, commit [Downgrade] event *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "sVw2" as (Vm2) "((%Hmow2' & %Homow2' & %eVwn2EV & %eVwn2SYNC & %LeVw2Vm2 & %NEqVw2Vm2 & %NLeV2Vw2 & %NEqV1V2 & _) &
    _ & omow↦2 & %LeVm2V2 & WCOMMIT)".

  rewrite last_lookup -omo_write_op_length in LASTewf2.
  replace (Init.Nat.pred (length omow2)) with (length omow2 - 1) in LASTewf2 by lia.
  rewrite LASTewf2 in Eqgenw2. inversion Eqgenw2. subst ew2.
  iDestruct (OmoEinfo_agree with "ewf2✓eVwf2 ew2✓eVw2") as %<-.
  rewrite eVwf2EV in eVw2EV. inversion eVw2EV. subst zwf2 Vw2.

  destruct ty2; [|by iDestruct "Hty2" as %[? _]].
  iDestruct "Hty2" as "[_ [%Hzw1 ->]]". subst zw1.

  (* Insert [Downgrade] event right after the latest observation in eView *)
  iDestruct (OmoEview_latest_elem with "⊒M") as (e1) "[MAXe1 %e1IN]".
  iDestruct (OmoAuth_OmoEview with "M●2 ⊒M") as %VALM.
  apply VALM in e1IN as He1.
  iDestruct (OmoAuth_wf with "M●2") as %[OMO_GOOD2 _].
  eapply lookup_omo_surjective in He1 as Heidx1; [|done]. destruct Heidx1 as [eidx1 Heidx1].
  eapply omo_stlist_length in OMO_GOOD2 as EQlenST2.
  have [st1 Hst1] : is_Some (stlist2 !! (gen_of eidx1)).
  { rewrite lookup_lt_is_Some -EQlenST2. apply lookup_omo_lt_Some in Heidx1. done. }

  iDestruct (OmoAuth_OmoEinfo with "M●2 e✓eV") as %HeV.
  iDestruct (OmoAuth_OmoEinfo' with "M●2 e✓eV") as %[eidx Heidx].
  iDestruct (ghost_map_lookup with "Hγsa2 e↪ainfo1") as %Hsarc2e.
  have [st Hst] : is_Some (stlist2 !! (gen_of eidx)).
  { rewrite lookup_lt_is_Some -EQlenST2. apply lookup_omo_lt_Some in Heidx. done. }
  have eINdom : e ∈ dom sarc2 by apply elem_of_dom_2 in Hsarc2e.

  iDestruct (big_sepS_elem_of _ _ e with "MAXe1") as "e≤e1"; [done|].
  iDestruct (OmoLe_Le with "M●2 e≤e1") as %LEgengen1; [done|done|].

  have LeV0V2 : V0 ⊑ V2 by clear -LeV0'V0'' LeV0''V1 LeV1V2; solve_lat.
  set opId := length E2.
  set M2 : eView := {[opId]} ∪ M.
  set eVop := mkOmoEvent Downgrade V2 M2.
  set E2' := E2 ++ [eVop].
  set gen1 := gen_of eidx1.
  set nst1 := (st1.1, (st1.2.1.1 ∪ {[opId]}, st1.2.1.2, st1.2.2)).

  have STEPop : step opId eVop st1 nst1.
  { eapply arc_step_Downgrade; try done; [set_solver-|..].
    - have eIN : e ∈ dom sarc2 by apply elem_of_dom_2 in Hsarc2e.
      specialize (strong_arc_persist _ _ _ _ _ _ _ _ OMO_GOOD2 Heidx HeV eVEV eIN VALsarcwarc2) as H.
      apply H in Hst1; [|done]. set_solver +Hst1.
    - unfold not. intros. specialize (weak_state_valid _ _ _ _ _ OMO_GOOD2 Hst1) as H'. apply H' in H. lia. }
  specialize (weak_arc_insert_gen_good _ _ _ _ _ _ OMO_GOOD2 Hst1 STEPop HInitWrite2 Alive2)
   as (stlist2' & Hgengood2 & Hstlist2').

  iMod "AU" as (????) "[>M●2' [_ Commit]]".
  iDestruct (OmoAuth_agree with "M●2 M●2'") as %(<- & <- & <- & <-). iCombine "M●2 M●2'" as "M●2".
  iDestruct (OmoSnapStates_get with "M●2") as "#ST◯2".
  iDestruct (OmoUB_into_gen with "M●2 MAXe1") as %MAXgen1; [done|].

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

  iAssert (⌜ size stf2.2.1.1 ≠ 0 ⌝)%I with "[-]" as %NZstf2.
  { iIntros "%Zsz". apply size_empty_inv in Zsz. fold_leibniz. rewrite Zsz dom_empty_iff_L in DOMwarc2. destruct nsf2.
    - symmetry in EQnsf2. apply size_empty_inv in EQnsf2. fold_leibniz. rewrite EQnsf2 dom_empty_iff_L in DOMsarc2.
      rewrite DOMsarc2 in Hsarc2e. done.
    - iDestruct "Hnsf2" as "(_ & _ & _ & e0↪ainfo & _)". iDestruct (ghost_map_lookup with "Hγwa2 e0↪ainfo") as %Hwarc2e0.
      rewrite DOMwarc2 in Hwarc2e0. done. }

  iDestruct (view_at_mono_2 _ V2 with "⊒ulcks2@Vwf2") as "⊒ulcks2@V2"; [solve_lat|].
  iDestruct (view_at_mono_2 _ V2 with "⊒Mw@V0''") as "⊒Mw@V2"; [solve_lat|].
  iDestruct (OmoEview_union_obj with "⊒Mw@V2 ⊒ulcks2@V2") as "⊒Mw'@V2".
  set ainfo2 := (ainfo1.1.1.1.1, ainfo1.1.1.1.2 ⊔ V2, ainfo1.1.1.2 ∪ {[opId]}, ainfo1.1.2, cas_only).
  set ainfo2' := ((qwa2/2)%Qp, ainfo2.1.1.1.2, ainfo2.1.1.2, ainfo2.1.2 ∪ ulcks2, cas_only).
  set sarc2' := <[e := ainfo2]> (delete e sarc2).
  set warc2' := <[opId := ainfo2']> warc2.
  iMod (ghost_map_delete with "Hγsa2 e↪ainfo1") as "Hγsa2".
  iMod (ghost_map_insert e ainfo2 with "Hγsa2") as "[Hγsa2 e↪ainfo2]"; [by apply lookup_delete|].
  iMod (ghost_map_insert opId ainfo2' with "Hγwa2") as "[Hγwa2 opId↪ainfo2']".
  { rewrite -not_elem_of_dom. unfold not. intros. apply VALwarc2 in H. lia. }

  replace (qsa2/2 + qwa2/2)%Qp with ((qsa2/2 + qwa2/2/2) + qwa2/2/2)%Qp; last first.
  { by rewrite -Qp.add_assoc -Qp.div_add_distr Qp.add_diag Qp.mul_div_r. }
  iDestruct "Hγb2" as "[Hγb2 Hγb']". iDestruct "Hγul2" as "[Hγul2 Hγul']".

  iMod ("Commit" $! V2 γs2' _ _ M2 with "[$⊒V2 $M●2' $WCOMMIT Hγb e↪ainfo2 opId↪ainfo2' Hγb' Hγul']") as "HΦ".
  { iSplitL; first iSplitL "Hγb e↪ainfo2".
    - repeat iExists _. iFrame "HN AInv ⊒M2@V2 ⊒Mw@V0'' ⊒Ms@V0'' e✓eV e↪ainfo2 Hγb". iSplit.
      + iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. clear -LeV0'V0'' LeV0''V1 LeV1V2. solve_lat.
      + iPureIntro. split_and!; try done; set_solver +eM SubainfoM.
    - repeat iExists _. iFrame "HN AInv ⊒M2@V2 ⊒Mw'@V2 ⊒Ms@V0'' opId✓eVop opId↪ainfo2' Hγb' Hγul'". iSplit; last iSplit.
      + iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. clear -LeV0'V0'' LeV0''V1 LeV1V2. solve_lat.
      + rewrite decide_False; [done|]. unfold not. intros. rewrite lookup_lt_is_Some in He1. lia.
      + iPureIntro. split_and!; try done; [set_solver-|by right;right;right|set_solver +SubainfoM|set_solver +SubainfoMw].
    - iPureIntro. split_and!; try done; [set_solver-|]. by eexists. }

  iDestruct (OmoAuth_wf with "M●2") as %[OMO_GOOD2' _].
  eapply weak_arc_insert_new_state in OMO_GOOD2 as (nstf2 & Hnstf2 & Hnstf2'); [|exact OMO_GOOD2'|done..].

  iMod ("Hclose" with "[-HΦ]") as "_".
  { repeat iExists _. iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγb2 Hγm2".
    iNext. do 4 iExists _. iExists nstf2. repeat iExists _. iCombine "⊒upds2@Vwf2 ⊒ulcks2@Vwf2 ⊒stf2w@Vwf2" as "RES".
    iDestruct (view_at_mono_2 _ Vm2 with "RES") as "(⊒upds2@Vm2 & ⊒ulcks2@Vm2 & ⊒stf2w@Vm2)"; [solve_lat|].
    iFrame "AllStrongs2' omos↦2 omow↦2 Hγu2 Hγd2 Hγl2 Hγul2 Hnsf2 esf2✓eVsf2 ewn2✓eVwn2 ⊒upds2@Vm2 ⊒ulcks2@Vm2".
    rewrite Hnstf2' /=. iFrame "⊒stf2s@Vsf2 ⊒stf2w@Vm2". iSplitR; last iSplitR; last iSplitR; last iSplitL; last iSplit.
    - iApply big_sepL_snoc. iFrame "AllEvents2 SeenPrevStrongopId".
    - rewrite Homow2' omo_append_w_write_op. iApply big_sepL_snoc. iSplit.
      + iApply big_sepL_forall. iIntros "%i %ew %Hew".
        iDestruct (big_sepL_lookup with "AllWeaks2") as (eVw zw) "(ew✓eVw & [%eVwEV %GEzw] & Hi)"; [exact Hew|].
        rewrite dom_insert_L. iExists eVw,zw. iFrame "ew✓eVw". iSplit; [done|]. destruct i; [done|].
        iDestruct "Hi" as (????) "(Mw◯ & ew'✓eVw' & Pures & CASE)". repeat iExists _. iFrame "Mw◯ ew'✓eVw' Pures".
        iDestruct "CASE" as "[CASE|[CASE|[CASE|CASE]]]"; [|by iRight;iLeft|by iRight;iRight;iLeft|by iRight;iRight;iRight].
        iLeft. iDestruct "CASE" as (??) "(e0↦ew & e0✓eV0 & e0⊒ew & %)". repeat iExists _. iFrame "e0↦ew e0✓eV0 e0⊒ew".
        iPureIntro. clear eVEV. des; split_and!; try done; [by left|].
        right. exists e'. split; [done|]. intros. apply H2. des. split; [done|].
        have [EQopId|IN] : 0 = opId ∨ 0 ∈ dom warc2; [set_solver +H4|subst opId; rewrite lookup_lt_is_Some in He1; lia|done].
      + rewrite dom_insert_L. iExists eVwn2,(size stf2.2.1.1 + 1)%Z. iFrame "ewn2✓eVwn2". iSplit.
        { iPureIntro. rewrite eVwn2EV. split; [done|]. lia. }
        rewrite -omo_write_op_length. destruct (length omow2) eqn:Hlen; [done|].
        rewrite -Hlen. rewrite -Hlen in LASTewf2. clear Hlen n.
        iExists omow2,ewf2,eVwf2,(size stf2.2.1.1). iFrame "Mw◯2 ewf2✓eVwf2". iSplit; [by rewrite eVwf2EV|].
        iLeft. iExists opId,eVop. iFrame "opId↦ewn2 opId✓eVop opId⊒ewn2".
        iPureIntro. split_and!; try done; [lia|]. left. done.
    - rewrite Homow2' omo_append_w_write_op. iApply big_sepL_snoc. iSplit.
      + iApply big_sepL_forall. iIntros "%i %ew %Hew".
        iDestruct (big_sepL_lookup with "AllLocks2") as (eVw zw) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
        iExists eVw,zw. iFrame "ew✓eVw". iPureIntro. split; [done|]. intros. apply COND in H. clear eVEV. des; [by left|].
        right. destruct (decide (e0 = e)) as [->|NEQ].
        * rewrite Hsarc2e in H. inversion H. subst ainfo0.
          exists e,ainfo2. rewrite lookup_insert. split; [done|]. set_solver +H0.
        * exists e0,ainfo0. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
      + iExists eVwn2,(size stf2.2.1.1 + 1)%Z. iFrame "ewn2✓eVwn2".
        iPureIntro. rewrite eVwn2EV. split; [done|]. intros. lia.
    - rewrite lookup_insert_ne; last first.
      { unfold not. intros. subst opId. rewrite lookup_lt_is_Some in He1. lia. }
      destruct (warc2 !! 0); [done|]. iFrame "P2".
    - iSplit; [|done]. iLeft. iExists opId. iFrame "opId⊒ewn2".
    - rewrite size_union; last first.
      { have NOTIN : opId ∉ stf2.2.1.1; [|set_solver +NOTIN]. unfold not. intros.
        rewrite -DOMwarc2 in H. apply VALwarc2 in H. lia. }
      rewrite size_singleton Homow2' omo_append_w_write_op last_snoc eVwn2EV.
      eapply (sarc_update_snoc_1 _ _ _ ainfo2 _ _ eVop) in Hsarc2e as H; try done; [|solve_lat|set_solver-].
      eapply (sarc_update_snoc_2 _ _ _ ainfo2 _ _ _ eVop) in Hsarc2e as H0; try done; [|set_solver-|by right;set_solver-].
      clear eVEV. des. iPureIntro. split_and!; try done.
      + simpl. replace (Z.of_nat (size stf2.2.1.1) + 1)%Z with (Z.of_nat (size stf2.2.1.1 + 1)) by lia. done.
      + rewrite map_fold_insert_L; [|by apply frac_sum_wf|]; last first.
        { rewrite -not_elem_of_dom. unfold not. intros. apply VALwarc2 in H11. lia. }
        rewrite map_fold_init_frac in Hqwa2. rewrite {1}/frac_sum /=. done.
      + rewrite dom_insert_L. unfold ArcsValid. intros. rewrite app_length /=.
        have [EQe0|e0IN] : e0 = opId ∨ e0 ∈ dom warc2; [set_solver +H11|subst e0; lia|apply VALwarc2 in e0IN; lia].
      + eapply (dom_same _ _ _ ainfo2) in Hsarc2e as EQdom. rewrite -EQdom dom_insert_L.
        unfold ArcsValid2. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H11. inversion H11. subst eV0. done.
        * rewrite lookup_app_1_ne in H11; [|done].
          apply VALsarcwarc2 in H11 as H12. destruct (eV0.(type)) eqn:HeV0; try done.
          unfold not. intros. have [EQe2|INe2] : e2 = opId ∨ e2 ∈ dom warc2; [set_solver +H13|..|done].
          subst e2. apply VALeid2 in H11. rewrite HeV0 in H11. lia.
      + unfold SeenWeakClone. intros. destruct (decide (e' = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H12. inversion H12. subst eV0. inversion H13.
        * rewrite lookup_app_1_ne in H12; [|done]. apply VALeid2 in H12 as H14. rewrite H13 in H14.
          rewrite lookup_insert_ne in H11; [|lia]. eapply SeenWeakClone2; try done.
      + rewrite omo_insert_w_write_op lookup_app_l; [|by rewrite take_length -omo_write_op_length; lia].
        rewrite lookup_take_Some. split; [done|]. lia.
      + rewrite Hnstf2. subst nstf2. simpl. done.
      + rewrite dom_insert_L DOMwarc2. set_solver-.
      + by rewrite /ArcAlive Forall_app Forall_singleton.
      + apply EventIdValid_update; try done.
      + rewrite H0 map_fold_insert_L; [|solve_lat|]; last first.
        { rewrite -not_elem_of_dom. unfold not. intros. apply VALwarc2 in H11. lia. }
        rewrite {2}/view_join_total /=.
        have LEainfoV1 : ainfo.1.1.1.2 ⊑ V1 by solve_lat.
        replace (Vbs2 ⊔ (Vbw2 ⊔ V2)) with ((Vbs2 ⊔ Vbw2) ⊔ V2) by solve_lat.
        replace ((((map_fold view_join_total Vp2 sarc2 ⊔ V2) ⊔ (((ainfo.1.1.1.2 ⊔ V1) ⊔ V2) ⊔ map_fold view_join_total Vp2 warc2)) ⊔ Vsf2) ⊔ Vm2)
          with ((((map_fold view_join_total Vp2 sarc2 ⊔ map_fold view_join_total Vp2 warc2) ⊔ Vsf2) ⊔ Vm2) ⊔ V2) by solve_lat. solve_lat.
      + solve_lat.
      + unfold SeenUpgrade. intros. destruct (decide (e0 = length E2)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H11. inversion H11. subst eV0. done.
        * rewrite lookup_app_1_ne in H11; [|done]. apply SeenUpgrade2 in H11. destruct (eV0.(type)); try done.
          des; [by left|]. right. exists e',ainfo0. rewrite lookup_insert_ne; [done|]. unfold not. intros. subst e'.
          apply elem_of_dom_2, VALwarc2 in H11. lia.
      + unfold ArcsSeen. intros. destruct (decide (e0 = opId)) as [->|NEQ].
        * rewrite lookup_insert in H11. inversion H11. subst ainfo0. apply LEsarc2 in Hsarc2e. solve_lat.
        * rewrite lookup_insert_ne in H11; [|done]. apply LEwarc2 in H11. done.
      + rewrite /StlistValid Forall_app Forall_cons. rewrite /StlistValid Forall_lookup in VALstlist2. split_and!.
        * rewrite Forall_lookup. intros. rewrite lookup_take_Some in H11. des. eapply VALstlist2; try done.
        * simpl in *. intros. eapply VALstlist2; [done|]. set_solver +H11.
        * rewrite Forall_lookup. intros.
          have [x' H11'] : is_Some (stlist2 !! (gen_of eidx1 + 1 + i)).
          { eapply interp_omo_length in Hgengood2 as Hlen. inversion Hlen.
            rewrite drop_length in H14. rewrite lookup_lt_is_Some. apply lookup_lt_Some in H11. lia. }
          specialize (Hstlist2' _ _ _ H11' H11). subst x.
          apply VALstlist2 in H11'; [|set_solver +H12]. done.
      + destruct (decide (nsf2 = 0)); [|done]. rewrite map_fold_insert_L; [solve_lat|solve_lat|].
        rewrite -not_elem_of_dom. unfold not. intros. apply VALwarc2 in H11. lia. }

  iModIntro. wp_pures. by iApply "HΦ".
Qed.


End Arc.
