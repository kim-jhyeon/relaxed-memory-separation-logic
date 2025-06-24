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

Lemma try_unwrap_spec :
  try_unwrap_spec' code.try_unwrap ArcInv StrongArc FakeArc.
Proof.
  intros N DISJ l tid γg q M e V0 P1 P2. iIntros "%PasFrac #⊒V0 SArc P1" (Φ) "AU".
  iDestruct "SArc" as (??????????) "(%&%&%&%&%&%& #HN & #AInv & #⊒M & #⊒Ms & #⊒Mw & #e✓eV & #⊒ainfo & Hγb & e↪ainfo &
    (-> & %Hainfo2 & %eM & %eVEV & %SubainfoM & %SubainfoMw))".
  wp_lam. wp_bind (casʳᵉˡ(_,_,_))%E.

  (* Inv access 1 *)
  iInv "AInv" as "H" "Hclose".
  iDestruct "H" as (?? γs1 ???????) "(%&%&%& %sarc1 & %warc1 & %qsa1 & %qwa1 & %alive1 & %E1 & %Es1 & %Ew1 & %omo1 & %omos1 &
    %omow1 & %stlist1 & %mos1 & %mow1 & %Mono1 & >HN' & >M●1 & >Ms●1 & >Mw●1 & >Hγsa1 & >Hγwa1 & >Hγb1 & >Hγm1 & Alive1)".
  gname_agree with "HN HN'". iClear "HN'".
  iDestruct (ghost_var_agree with "Hγb Hγb1") as %<-.

  iDestruct (OmoEview_update with "M●1 ⊒M ⊒Mw") as (Mw') "(M●1 & #⊒Mw' & M⊢Mw' & %SubMwMw')".
  iDestruct (OmoEview_update with "M●1 ⊒M ⊒Ms") as (Ms') "(M●1 & #⊒Ms' & M⊢Ms' & %SubMsMs')".
  iCombine "⊒V0 ⊒ainfo" as "⊒V0'". rewrite monPred_in_view_op. set V0' := V0 ⊔ ainfo.1.1.1.2.
  iCombine "⊒M ⊒Ms ⊒Mw ⊒ainfo ⊒Mw' P1 AU" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0'") as (V0'')
    "(#⊒V0'' & %LeV0'V0'' & (#⊒M@V0'' & #⊒Ms@V0'' & #⊒Mw@V0'' & #⊒ainfo@V0'' & #⊒Mw'@V0'' & P1@V0'' & AU@V0''))".

  iDestruct "Alive1" as (Vbs1 Vbw1 ty1 uf1 stf1 esf1 ewf1 eVsf1 eVwf1 nsf1) "(%zwf1 & %Vsf1 & %Vwf1 & %Vp1 & %qsa1a & %qsa1b & %qu1 & %qd1 & %upds1 &
    %dgds1 & %lcks1 & %ulcks1 & >#AllEvents1 & >#AllStrongs1 & >#AllWeaks1 & >omos↦1 & >omow↦1 & >Hγu1 & >Hγd1 & >Hγl1 & >Hγul1 &
    >#AllLocks1 & [>#⊒upds1@Vwf1 >#⊒ulcks1@Vwf1] & >#esf1✓eVsf1 & >#ewf1✓eVwf1 & Hnsf1 & P2 & Hty1 & >#⊒stf1s@Vsf1 & >#⊒stf1w@Vwf1 & >Pures)".
  iDestruct "Pures" as %(Subuf1 & LASTesf1 & LASTewf1 & eVsf1EV & eVwf1EV & Hqsa1 & Hqwa1 & VALsarc1 & VALwarc1 & VALsarcwarc1 & SeenClone1 &
    SeenWeakClone1 & HInitWrite1 & LASTstf1 & DOMsarc1 & DOMwarc1 & EQqsa1 & Alive1 & VALeid1 & LeVbs1Vbw1 & GeVsf1 & GeVwf1 &
    SeenUpgrade1 & SeenDowngrade1 & SeenUnlock1 & LEsarc1 & LEwarc1 & VALstlist1 & LeVsf1 & EQnsf1).
  iDestruct (OmoAuth_omo_nonempty with "Ms●1") as %Nomos1.
  iDestruct (OmoSnapOmo_get with "Ms●1") as "#Ms◯1".
  iDestruct (OmoAuth_wf with "M●1") as %[OMO_GOOD1 _].
  iDestruct (OmoAuth_wf with "Ms●1") as %[OMO_GOODs1 _].
  eapply omo_stlist_length in OMO_GOOD1 as EQlenST1.
  iDestruct (OmoAuth_OmoEview with "M●1 ⊒M") as %VALM.

  iMod (rel_objectively_intro (⊒∅) tid with "[]") as "#⊒∅".
  { iApply objective_objectively. iApply monPred_in_bot. }

  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅ with "[$Ms●1 $⊒Ms' $omos↦1 $⊒V0'']"); try done; [solve_ndisj|].
  iIntros (b1 es1 gens1 vs1 Vs1 V1 mos1' omos1' eVs1 eVsn1)
    "(Pures & #MAXes1 & #es1✓eVs1 & #esn1✓eVsn1 & Ms●1 & #⊒V1 & #⊒Ms1@V1 & omos↦1 & CASE)".
  iDestruct "Pures" as %(Eqgens1 & eVs1EV & LeV0''V1).
  iDestruct "CASE" as "[(Pures & _ & #es1=esn1 & RCOMMIT) | [Pures sVs1]]".
  { (* CAS failed, commit [UnwrapFail] event *)
    iDestruct "Pures" as %(-> & NEQvs1 & -> & Homos1' & eVsn1EV & eVsn1SYNC).

    set ainfo' := (ainfo.1.1.1.1, ainfo.1.1.1.2 ⊔ V1, ainfo.1.1.2, ainfo.1.2, cas_only).
    set sarc1' := <[e := ainfo']> (delete e sarc1).
    iDestruct (ghost_map_lookup with "Hγsa1 e↪ainfo") as %Hsarc1e.
    iMod (ghost_map_delete with "Hγsa1 e↪ainfo") as "Hγsa1".
    iMod (ghost_map_insert e ainfo' with "Hγsa1") as "[Hγsa1 e↪ainfo]"; [by apply lookup_delete|].

    have LeV0V1 : V0 ⊑ V1 by solve_lat.
    set opId := length E1.
    set M1 : eView := {[opId]} ∪ M.
    set eVop := mkOmoEvent (UnwrapFail e) V1 M1.

    (* Commit position: largest generation
        among events in current eView and corresponding event of the strong count that we've just read *)
    iDestruct (big_sepL_lookup with "AllStrongs1") as (e1 st1 eVs1')
      "(e1↦es1 & e1⊒es1 & e1↪st1 & es1✓eVs1' & MONO✓e1 & %eVs1'EV & Hgens1)"; [exact Eqgens1|].
    iDestruct (OmoEinfo_agree with "es1✓eVs1 es1✓eVs1'") as %<-.
    rewrite eVs1EV /= in eVs1'EV. inversion eVs1'EV. subst vs1.
    iDestruct (OmoAuth_OmoCW_l' with "M●1 e1↦es1") as %[eidx1 Heidx1].
    set gen1 := gen_of eidx1. (* candidate #1 *)

    iDestruct (OmoEview_latest_elem with "⊒M") as (e2) "[MAXe2 %e2IN]".
    apply VALM in e2IN as He2. eapply lookup_omo_surjective in He2 as Heidx2; [|done].
    destruct Heidx2 as [eidx2 Heidx2].
    set gen2 := gen_of eidx2. (* candidate #2 *)

    set gen := gen1 `max` gen2.
    have LEgen1gen : gen1 ≤ gen by lia.
    iAssert (⌜ size st1.1.1.1 ≠ 0 ⌝ ∗ ((⌜ gens1 = length omos1 - 1 ⌝) ∨ (∃ e1' es1' eidx1', OmoCW γg γes e1' es1' ∗
      ⌜ omo_write_op omos1 !! (gens1 + 1)%nat = Some es1' ∧ lookup_omo omo1 eidx1' = Some e1' ∧ gen < gen_of eidx1' ⌝)))%I with "[-]" as "[%NZst1 #UBgen]".
    { destruct (decide (gens1 = length omos1 - 1)) as [->|NEQ].
      { iSplit; [|by iLeft]. iIntros "%Zsz".
        replace (length omos1 - 1) with (Init.Nat.pred (length omos1)) in Eqgens1 by lia.
        rewrite omo_write_op_length -last_lookup LASTesf1 in Eqgens1. inversion Eqgens1. subst es1.
        iDestruct (OmoEinfo_agree with "esf1✓eVsf1 es1✓eVs1") as %<-.
        rewrite eVsf1EV in eVs1EV. inversion eVs1EV. subst nsf1 Vs1. rewrite Zsz in H0.
        have SZstf1 : size stf1.1.1.1 = 0 by lia.
        apply size_empty_inv in SZstf1. fold_leibniz. rewrite SZstf1 in DOMsarc1.
        apply elem_of_dom_2 in Hsarc1e. rewrite DOMsarc1 in Hsarc1e. done. }

      have [es1' Hes1'] : is_Some (omo_write_op omos1 !! (gens1 + 1)%nat).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Eqgens1. rewrite omo_write_op_length in NEQ. lia. }
      iDestruct (big_sepL_lookup with "AllStrongs1") as (e1' st1' eVs1')
        "(e1'↦es1' & e1'⊒es1' & e1'↪st1' & es1'✓eVs1' & MONO✓e1' & %eVs1'EV' & Hgens1')"; [exact Hes1'|].
      replace (gens1 + 1) with (S gens1) by lia.
      iDestruct "Hgens1'" as (omos1'' e1'' es1'' eV1' eVs1'' st1'')
        "(Ms◯1' & e1''↦es1'' & e1'✓eV1' & es1''✓eVs1'' & e1''↪st1'' & _ & (%Hes1'' & %eVs1''EV & %NZst1'' & %CASE))".
      iDestruct (OmoAuth_OmoSnapOmo with "Ms●1 Ms◯1'") as %PREFIXomos1.
      replace (S gens1 - 1) with gens1 in Hes1'' by lia. rewrite -lookup_omo_wr_event in Hes1''.
      eapply omo_prefix_lookup_Some in Hes1''; [|exact PREFIXomos1].
      rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op Eqgens1 in Hes1''. inversion Hes1''. subst es1''.
      iDestruct (OmoCW_agree_2 with "e1↦es1 e1''↦es1''") as %[_ <-].
      iDestruct (OmoSnap_agree with "e1↪st1 e1''↪st1''") as %<-. iSplit; [done|]. iRight.

      iDestruct (OmoAuth_OmoCW_l' with "M●1 e1'↦es1'") as %[eidx1' Heidx1'].
      iDestruct (OmoLe_get _ _ _ _ _ _ (wr_event gens1) (wr_event (gens1 + 1)) with "Ms●1") as "#es1≤es1'".
      { by rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op. }
      { by rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op. } { simpl. lia. }
      iDestruct (CWMono_acc with "Hγm1 MONO✓e1 MONO✓e1' e1↦es1 e1'↦es1' es1≤es1'") as "#e1≤e1'".
      iDestruct (OmoLe_Le with "M●1 e1≤e1'") as %LEgen; [done|done|].

      destruct (decide (gen_of eidx1 = gen_of eidx1')) as [EQgen|NEQgen].
      { (* Contradiction. Generations of two events of adjacent strong count messages cannot be the same *)
        iDestruct (OmoEq_get with "M●1") as "#e1=e1'"; [exact Heidx1|exact Heidx1'|done|].
        iDestruct (OmoSnap_agree' with "e1↪st1 e1'↪st1' e1=e1'") as %<-. destruct CASE as [[EQ _]|[EQ _]]; lia. }
      have LTgen : gen_of eidx1 < gen_of eidx1' by lia.

      destruct (le_lt_dec gen2 gen1) as [LEgen21|LTgen12].
      { iExists e1',es1',eidx1'. iFrame "e1'↦es1'". iPureIntro. replace (S gens1) with (gens1 + 1) by lia.
        split_and!; try done. lia. }

      iAssert ( (∃ es2, OmoCW γg γes e2 es2 ∗ OmoHb γg γes e2 es2 ∗ CWMonoValid γm e2)
              ∨ SeenPrevStrong γg γes (omo_write_op omos1) e2)%I with "[-]" as "#CASE".
      { destruct He2 as [eV2 HeV2].
        iDestruct (big_sepL_lookup with "AllEvents1") as "Inner"; [exact HeV2|].
        destruct (eV2.(type)); try (by iLeft); try (by iRight). }
      iDestruct "CASE" as "[(%es2 & e2↦es2 & e2⊒es2 & MONO✓e2)|He2]".
      - iDestruct (OmoHb_HbIncluded with "e2⊒es2 M⊢Ms'") as %es2Ms'; [done|].
        iDestruct (big_sepS_elem_of with "MAXes1") as "es2≤es1"; [exact es2Ms'|].
        iDestruct (CWMono_acc with "Hγm1 MONO✓e2 MONO✓e1 e2↦es2 e1↦es1 es2≤es1") as "#e2≤e1".
        iDestruct (OmoLe_Le with "M●1 e2≤e1") as %LE; [done|done|]. lia.
      - iDestruct "He2" as "[(%ef1 & %esf1' & %esf1eq & ef1≤e2 & esf1=esf1eq & ef1↦esf1 & e2⊒esf1eq & %LASTesf1')|
          (%el1 & %er1 & %esl1 & %esl1eq & %esr1 & %gensl1 & el1≤e2 & e2<er1 & esl1=esl1eq & el1↦esl1 & er1↦esr1 &
            e2⊒esl1eq & [%Hesl1 %Hesr1])]".
        + rewrite LASTesf1 in LASTesf1'. inversion LASTesf1'. subst esf1'. clear LASTesf1'.
          rewrite last_lookup -omo_write_op_length in LASTesf1.
          replace (Init.Nat.pred (length omos1)) with (length omos1 - 1) in LASTesf1 by lia.
          iDestruct (OmoHb_HbIncluded with "e2⊒esf1eq M⊢Ms'") as %esf1eqMs'; [done|].
          iDestruct (big_sepS_elem_of with "MAXes1") as "esf1eq≤es1"; [exact esf1eqMs'|].
          iDestruct (OmoEq_Le_trans with "esf1=esf1eq esf1eq≤es1") as "esf1≤es1".
          iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event (length omos1 - 1)) (wr_event gens1) with "Ms●1 esf1≤es1") as %LE.
          { by rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op. }
          { by rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op. }
          simpl in LE. apply lookup_lt_Some in Eqgens1. rewrite -omo_write_op_length in Eqgens1. lia.
        + destruct (le_lt_dec gensl1 gens1) as [LE|LT].
          * iDestruct (OmoLe_get _ _ _ _ _ _ (wr_event (gensl1 + 1)) (wr_event (gens1 + 1)) with "Ms●1") as "#esr1≤es1'".
            { by rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op. }
            { by rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op. } { simpl. lia. }
            iDestruct (big_sepL_lookup with "AllStrongs1") as (er1' str1 eVsr1) "(er1'↦esr1 & _ & _ & _ & MONO✓er1 & _)"; [exact Hesr1|].
            iDestruct (OmoCW_agree_2 with "er1↦esr1 er1'↦esr1") as %[_ <-].
            iDestruct (CWMono_acc with "Hγm1 MONO✓er1 MONO✓e1' er1↦esr1 e1'↦es1' esr1≤es1'") as "#er1≤e1'".
            iDestruct (OmoLt_Le_trans with "e2<er1 er1≤e1'") as "e2<e1'".
            iDestruct (OmoLt_Lt with "M●1 e2<e1'") as %LT; [done|done|].
            iExists e1',es1',eidx1'. iFrame "e1'↦es1'". iPureIntro. replace (S gens1) with (gens1 + 1) by lia.
            split_and!; try done. lia.
          * iDestruct (OmoHb_HbIncluded with "e2⊒esl1eq M⊢Ms'") as %esl1eqMs'; [done|].
            iDestruct (big_sepS_elem_of with "MAXes1") as "esl1eq≤es1"; [exact esl1eqMs'|].
            iDestruct (OmoEq_Le_trans with "esl1=esl1eq esl1eq≤es1") as "esl1≤es1".
            iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event gensl1) (wr_event gens1) with "Ms●1 esl1≤es1") as %LE; [..|simpl in LE; lia];
            by rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op. }

    iDestruct (OmoAuth_OmoEinfo with "M●1 e✓eV") as %HeV.
    iDestruct (OmoAuth_OmoEinfo' with "M●1 e✓eV") as %[eidx Heidx].
    have eINdom : e ∈ dom sarc1 by apply elem_of_dom_2 in Hsarc1e.
    specialize (strong_arc_persist e eidx eV _ _ _ _ _ OMO_GOOD1 Heidx HeV eVEV eINdom VALsarcwarc1) as Hstlist1.

    iAssert (⌜ gen_of eidx ≤ gen1 ⌝)%I with "[-]" as %LEgene1.
    { iDestruct (big_sepL_lookup with "AllEvents1") as "Inner"; [exact HeV|]. des;
      rewrite eVEV; iDestruct "Inner" as (es) "(e↦es & e⊒es & MONO✓e)";
      (iDestruct (OmoHb_HbIncluded with "e⊒es M⊢Ms'") as %esMs'; [done|]);
      (iDestruct (big_sepS_elem_of with "MAXes1") as "es≤es1"; [exact esMs'|]);
      iDestruct (CWMono_acc with "Hγm1 MONO✓e MONO✓e1 e↦es e1↦es1 es≤es1") as "#e≤e1";
      iDestruct (OmoLe_Le with "M●1 e≤e1") as %LE; done. }

    iDestruct (OmoAuth_OmoSnap with "M●1 e1↪st1") as %Hst1; [done|].
    eapply Hstlist1 in Hst1 as eINst1; [|done].
    have SSub : {[e]} ⊂ st1.1.1.1.
    { have Sub : {[e]} ⊆ st1.1.1.1 by clear -eINst1; set_solver.
      destruct (decide (st1.1.1.1 = {[e]})) as [EQ|NEQ]; [|set_solver +Sub NEQ].
      apply (f_equal size) in EQ. rewrite size_singleton in EQ. rewrite EQ in NEQvs1. inversion NEQvs1. lia. }

    iAssert (∀ i st, ⌜ stlist1 !! i = Some st → gen_of eidx1 ≤ i → i ≤ gen → st1.1.1.1 = st.1.1.1 ⌝)%I with "[M●1 Ms●1 Hγm1]" as %EQst1.
    { iIntros (i st) "%Hst %LE1 %LE2". iInduction LE1 as [|i] "IH" forall (st LE2 Hst).
      - rewrite Hst1 in Hst. inversion Hst. subst st. done.
      - have [st' Hst'] : is_Some (stlist1 !! i) by rewrite lookup_lt_is_Some; apply lookup_lt_Some in Hst; lia.
        iDestruct ("IH" $! st' with "[] [] M●1 Ms●1 Hγm1") as %EQst1st'; [iPureIntro; lia|done|].
        have [e' He'] : is_Some (omo_write_op omo1 !! (i + 1)%nat).
        { apply lookup_lt_is_Some. rewrite -omo_write_op_length EQlenST1. apply lookup_lt_Some in Hst. lia. }
        replace (S i) with (i + 1) in Hst by lia. rewrite -lookup_omo_wr_event in He'.
        eapply lookup_omo_event_valid in He' as HeV'; [|done]. destruct HeV' as [eV' HeV'].
        eapply omo_write_op_step in OMO_GOOD1 as STEP; try done.

        iAssert (⌜ st1.1.1.1 = st.1.1.1 ⌝ ∨
          (∃ es', OmoCW γg γes e' es' ∗ OmoHb γg γes e' es' ∗ CWMonoValid γm e'))%I with "[]" as "#CASE".
        { inversion STEP; try (iLeft; iPureIntro; subst st; rewrite EQst1st'; done);
          (iDestruct (big_sepL_lookup with "AllEvents1") as "Inner"; [exact HeV'|]);
          rewrite EVENT; iRight; subst; iFrame "Inner". }
        iDestruct "CASE" as "[%|(%es' & e'↦es' & e'⊒es' & MONO✓e')]"; [done|].

        iDestruct (OmoAuth_OmoCW_r' with "Ms●1 e'↦es'") as %[seidx' Hseidx'].
        destruct (le_lt_dec (gen_of seidx') gens1) as [LE|LT].
        { (* Contradicting case *)
          iDestruct (OmoLe_get _ _ _ _ _ _ seidx' (wr_event gens1) with "Ms●1") as "#es'≤es1".
          { done. } { by rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op. } { simpl. done. }
          iDestruct (CWMono_acc with "Hγm1 MONO✓e' MONO✓e1 e'↦es' e1↦es1 es'≤es1") as "#e'≤e1".
          iDestruct (OmoLe_Le with "M●1 e'≤e1") as %LE'; [done|done|]. simpl in LE'. lia. }

        iDestruct "UBgen" as "[%|(%er1 & %esr1 & %eidxr1 & er1↦esr1 & (%Hesr1 & %Her1 & %LT'))]".
        { apply lookup_omo_lt_Some in Hseidx'. rewrite Homos1' omo_insert_r_length in Hseidx'. lia. }

        iDestruct (big_sepL_lookup with "AllStrongs1") as (er1' str1 eVsr1) "(er1'↦esr1 & _ & _ & _ & MONO✓er1 & _)"; [exact Hesr1|].
        iDestruct (OmoCW_agree_2 with "er1↦esr1 er1'↦esr1") as %[_ <-].
        iDestruct (OmoLe_get _ _ _ _ _ _ (wr_event (gens1 + 1)) seidx' with "Ms●1") as "#esr1≤es'".
        { by rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op. } { done. } { simpl. lia. }
        iDestruct (CWMono_acc with "Hγm1 MONO✓er1 MONO✓e' er1↦esr1 e'↦es' esr1≤es'") as "#er1≤e'".
        iDestruct (OmoLe_Le with "M●1 er1≤e'") as %LE; [done|done|]. simpl in *. lia. }

    have [st Hst] : is_Some (stlist1 !! gen).
    { rewrite lookup_lt_is_Some -EQlenST1. apply lookup_omo_lt_Some in Heidx1, Heidx2. lia. }
    eapply EQst1 in Hst as EQst1st; [|done|done]. rewrite EQst1st in SSub.

    iDestruct (view_at_elim with "⊒V0'' AU@V0''") as "AU".
    iMod "AU" as (????) "[>M●1' [_ Commit]]".
    iDestruct (OmoAuth_agree with "M●1 M●1'") as %(<- & <- & <- & <-). iCombine "M●1 M●1'" as "M●1".
    iDestruct (view_at_mono_2 _ V1 with "⊒M@V0''") as "⊒M@V1"; [solve_lat|].
    iDestruct (OmoUB_into_gen with "M●1 MAXe2") as %MAXe2; [done|].
    apply (OmoUBgen_mono _ _ _ gen) in MAXe2 as MAXgen; [|lia].
    iMod (OmoAuth_insert_ro_gen with "M●1 ⊒M@V1 RCOMMIT []") as "(M●1 & #⊒M1@V1 & #opId↦esn1 & #opId↪st & #opId✓eVop & RCOMMIT)".
    { have ? : step opId eVop st st by eapply arc_step_UnwrapFail; try done; set_solver-. done. }
    iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ (length Es1) ({[length Es1]} ∪ Ms') with "M●1 [] opId✓eVop") as "[M●1 #opId⊒esn1]".
    { set_solver-. } { iFrame "⊒Ms1@V1". }
    iDestruct (OmoHbToken_finish with "M●1") as "[M●1 M●1']".

    iAssert (OmoLe γg e1 opId)%I with "[-]" as "#e1≤opId".
    { have [egen Hegen] : is_Some (omo_read_op omo1 !! gen).
      { rewrite lookup_lt_is_Some -omo_read_op_length. apply lookup_omo_lt_Some in Heidx1, Heidx2. lia. }
      iApply (OmoLe_get _ _ _ _ _ _ eidx1 (ro_event gen (length egen)) with "M●1"); [..|simpl;lia].
      - eapply (lookup_omo_before_insert_r _ eidx1 _ _ (length E1)) in Hegen as Heidx1'. rewrite Heidx1'.
        rewrite decide_False; [done|]. unfold not. intros. rewrite H in Heidx1.
        rewrite lookup_omo_ro_event Hegen /= in Heidx1. apply lookup_lt_Some in Heidx1. lia.
      - rewrite lookup_omo_ro_event omo_insert_r_read_op. rewrite list_lookup_alter Hegen /= lookup_app_1_eq. done. }

    iAssert (⌜ gens1 = length omos1 - 1 ⌝ ∨
      (∃ (e1' es1' : event_id), OmoCW γg γes e1' es1' ∗ OmoLt γg opId e1' ∗
        ⌜omo_write_op omos1 !! (gens1 + 1)%nat = Some es1'⌝))%I with "[-]" as "#UBopId".
    { iDestruct "UBgen" as "[%Hgens1|(%e1' & %es1' & %eidx1' & e1'↦es1' & (%Hes1' & %Heidx1' & %LTeidx1'))]"; [by iLeft|].
      have [egen Hegen] : is_Some (omo_read_op omo1 !! gen).
      { rewrite lookup_lt_is_Some -omo_read_op_length. apply lookup_omo_lt_Some in Heidx1, Heidx2. lia. }
      iDestruct (OmoLt_get _ _ _ _ _ _ (ro_event gen (length egen)) eidx1' with "M●1") as "#opId<e1'".
      { rewrite lookup_omo_ro_event omo_insert_r_read_op list_lookup_alter Hegen /= lookup_app_1_eq. done. }
      { eapply (lookup_omo_before_insert_r _ eidx1' _ _ (length E1)) in Hegen as Heidx1''. rewrite Heidx1''.
        rewrite decide_False; [done|]. unfold not. intros. rewrite H lookup_omo_ro_event Hegen /= in Heidx1'.
        apply lookup_lt_Some in Heidx1'. lia. } { done. }
      iRight. iExists e1',es1'. iFrame "e1'↦es1' opId<e1'". done. }

    iMod ("Commit" $! false V1 _ _ _ M1 with "[$⊒V1 $M●1' $⊒M1@V1 $RCOMMIT Hγb e↪ainfo $P1@V0'']") as "HΦ".
    { iSplitR; [iPureIntro; split_and!; try done; set_solver-|]. iSplitL.
      - repeat iExists _. iFrame "HN AInv e↪ainfo ⊒Ms@V0'' ⊒Mw@V0'' e✓eV". subst ainfo'. simpl. iFrame "Hγb". iSplit.
        + iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. clear -LeV0'V0'' LeV0''V1. solve_lat.
        + iPureIntro. split_and!; try done; clear -eM SubainfoM; set_solver.
      - iPureIntro. split_and!; try done. exists gen. split; [done|]. apply lookup_omo_lt_Some in Heidx1, Heidx2. lia. }

    iMod ("Hclose" with "[-HΦ]") as "_".
    { iNext. repeat iExists _. iFrame "HN M●1 Ms●1 Mw●1 Hγwa1 Hγsa1 Hγb1 Hγm1". rewrite Homos1' omo_insert_r_write_op.
      repeat iExists _. iFrame "AllStrongs1 AllWeaks1 omos↦1 omow↦1 Hγu1 Hγd1 Hγl1 Hγul1 Hnsf1 P2 ⊒upds1@Vwf1 ⊒ulcks1@Vwf1
        esf1✓eVsf1 ewf1✓eVwf1 ⊒stf1s@Vsf1 ⊒stf1w@Vwf1". iSplitR; last iSplitR; last iSplitL.
      - iApply big_sepL_snoc. iFrame "AllEvents1". simpl.
        iDestruct "UBopId" as "[%Hgens1|(%e1' & %es1' & e1'↦es1' & opId<e1' & %Hes1')]".
        + iLeft. iExists e1,es1,(length Es1). iFrame "e1≤opId es1=esn1 e1↦es1 opId⊒esn1".
          rewrite Hgens1 in Eqgens1. replace (length omos1 - 1) with (Init.Nat.pred (length omos1)) in Eqgens1 by lia.
          rewrite omo_write_op_length -last_lookup in Eqgens1. done.
        + iRight. iExists e1,e1',es1,(length Es1),es1',gens1. iFrame "e1≤opId opId<e1' es1=esn1 e1↦es1 e1'↦es1' opId⊒esn1". done.
      - iApply big_sepL_forall. iIntros (i ew) "%Hew".
        iDestruct (big_sepL_lookup with "AllLocks1") as (eVw z) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
        iExists eVw,z. iFrame "ew✓eVw". iPureIntro. split; [done|]. intros. apply COND in H. destruct H as [H|H]; [by left|].
        destruct H as (e' & ainfo'' & He' & e'IN). right. destruct (decide (e' = e)) as [->|NEQ].
        + rewrite Hsarc1e in He'. inversion He'. subst ainfo''.
          exists e,ainfo'. rewrite lookup_insert. split; [done|]. clear -e'IN. set_solver.
        + exists e',ainfo''. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
      - iApply (append_only_type_condition_update with "Hty1"); try done.
      - iPureIntro. eapply (sarc_update_snoc_1 _ _ _ ainfo' _ _ eVop) in Hsarc1e as H; try done; [|solve_lat].
        eapply (sarc_update_snoc_2 _ _ _ ainfo' _ _ _ eVop) in Hsarc1e as H0; try done. clear eVEV. des. split_and!; try done.
        + by rewrite omo_insert_r_write_op.
        + by rewrite /ArcAlive Forall_app Forall_singleton.
        + apply EventIdValid_update; [done|]. simpl. apply VALM in eM. rewrite lookup_lt_is_Some in eM. done.
        + rewrite H0. replace ((Vbs1 ⊔ V1) ⊔ Vbw1) with ((Vbs1 ⊔ Vbw1) ⊔ V1) by solve_lat. clear -LeVbs1Vbw1. solve_lat. }

    iModIntro. wp_pures. by iApply "HΦ". }

  (* CAS success, commit [StrongDrop] event *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "sVs1" as (Vm1) "((%Hmos1' & -> & %eVsn1EV & %eVsn1SYNC & %LeVs1Vm1 & %NEqVs1Vm1 & %NLeV1Vs1 &
    %NEqV0''V1 & %LeV1Vm1) & _ & #⊒Vm1 & WCOMMIT)".

  set sarc1' := delete e sarc1.
  iDestruct (ghost_map_lookup with "Hγsa1 e↪ainfo") as %Hsarc1e.
  iMod (ghost_map_delete with "Hγsa1 e↪ainfo") as "Hγsa1".

  replace (length omos1 - 1) with (Init.Nat.pred (length omos1)) in Eqgens1 by lia.
  rewrite omo_write_op_length -last_lookup LASTesf1 in Eqgens1. inversion Eqgens1. subst es1. clear Eqgens1.
  iDestruct (OmoEinfo_agree with "esf1✓eVsf1 es1✓eVs1") as %<-.
  rewrite eVsf1EV in eVs1EV. inversion eVs1EV. subst nsf1 Vs1.
  have SZstf1 : size stf1.1.1.1 = 1 by lia. rewrite SZstf1. clear H0.
  have EQstf1 : stf1.1.1.1 = {[e]}.
  { apply size_1_elem_of in SZstf1 as [x EQstf1]. fold_leibniz.
    apply elem_of_dom_2 in Hsarc1e. rewrite DOMsarc1 EQstf1 elem_of_singleton in Hsarc1e. subst x. done. }
  have EQsarc1' : sarc1' = ∅.
  { apply map_size_empty_inv. apply (f_equal size) in DOMsarc1. rewrite SZstf1 size_dom in DOMsarc1.
    rewrite map_size_delete Hsarc1e DOMsarc1. done. }

  iDestruct "Hnsf1" as "(P1@Vp1 & (P1@Vsf1 & #⊒dgds1@Vsf1 & #⊒lcks1@Vsf1) & #He0 & e0↪ainfo & Hγb' & Hγul & ->)".
  set V1' := V1 ⊔ Vm1.
  (* FIXME: The following replaces ((1 / 2)%Qp, Vp1, ∅, ∅, cas_only) into ainfo1, which is incorrect. *)
  (* set ainfo1 := ((1/2)%Qp, ainfo.1.1.1.2 ⊔ V1, ∅, ∅, cas_only). *)
  have [ainfo1 Hainfo1] : ∃ (ainfo1 : ainfo_type), ainfo1 = ((1/2)%Qp, ainfo.1.1.1.2 ⊔ V1', ∅, ∅, cas_only) by eexists.
  set warc1' := <[0:=ainfo1]> (delete 0 warc1).
  set dgds1' := dgds1 ∪ M.
  set lcks1' := lcks1 ∪ Mw.
  iDestruct (ghost_map_lookup with "Hγwa1 e0↪ainfo") as %Hwarc1e0.
  iMod (ghost_map_delete with "Hγwa1 e0↪ainfo") as "Hγwa1".
  iMod (ghost_map_insert 0 ainfo1 with "Hγwa1") as "[Hγwa1 e0↪ainfo1]"; [by rewrite lookup_delete|].
  iMod (ghost_var_update dgds1' with "Hγd1") as "[Hγd1 Hγd1']".
  iMod (ghost_var_update lcks1' with "Hγl1") as "[Hγl1 Hγl1']".

  rewrite EQstf1 in DOMsarc1. apply dom_singleton_inv_L in DOMsarc1 as [x EQsarc1].
  rewrite EQsarc1 lookup_singleton in Hsarc1e. inversion Hsarc1e. subst x.
  rewrite EQsarc1 map_fold_singleton_frac_sum /frac_sum /= in Hqsa1.

  have LeV0V1' : V0 ⊑ V1' by clear -LeV0'V0'' LeV0''V1; solve_lat.
  set opId := length E1.
  (* FIXME: Below command goes wrong *)
  (* set M1 : eView := {[opId]} ∪ (M ∪ stf1.1.2 ∪ dgds1). *)
  have [M1 HM1] : ∃ (M1 : eView), M1 = {[opId]} ∪ (M ∪ dgds1 ∪ stf1.1.2) by eexists.
  set eVop := mkOmoEvent (StrongDrop e true) V1' M1.
  set stnf1 : arc_state := ((∅, stf1.1.1.2, stf1.1.2), stf1.2).

  (* Collect P1 into full ownership *)
  have LeVp1ainfo : Vp1 ⊑ ainfo.1.1.1.2 by apply (LEsarc1 e); rewrite EQsarc1 lookup_singleton.
  iAssert (@{V1'} P1 1%Qp)%I with "[P1@Vp1 P1@Vsf1 P1@V0'']" as "P1@V1'".
  { iDestruct (view_at_mono_2 _ V1' with "P1@Vp1") as "P1@V1'".
    { clear -LeVp1ainfo LeV0'V0'' LeV0''V1. solve_lat. }
    iDestruct (view_at_mono_2 _ V1' with "P1@Vsf1") as "P1@V1''"; [solve_lat|].
    iDestruct (view_at_mono_2 _ V1' with "P1@V0''") as "P1@V1'''"; [solve_lat|].
    iCombine "P1@V1' P1@V1'' P1@V1'''" as "P1". rewrite Qp.add_assoc -EQqsa1 Qp.add_comm Hqsa1. done. }

  iCombine "Hγb Hγb1" as "Hγb1".
  replace (ainfo.1.1.1.1/2 + (qsa1/2 + qwa1/2))%Qp with (1/2 + qwa1/2)%Qp; [|by rewrite -Hqsa1 Qp.div_add_distr Qp.add_assoc].

  iAssert (|={_,_}=> @{V1'} ((emp -∗ Φ #true) ∗
    OmoAuth γg γs1 (1/2)%Qp (E1 ++ [eVop]) (omo_append_w omo1 opId []) (stlist1 ++ [stnf1]) _ ∗ OmoEinfo γg opId eVop ∗
    OmoCW γg γes opId (length Es1) ∗ OmoHb γg γes opId (length Es1) ∗ OmoSnap γg γs1 opId stnf1))%I
      with "[AU@V0'' M●1 P1@V1' Hγb' Hγul Hγd1 WCOMMIT e0↪ainfo1]" as ">(HΦ & M●1 & #opId✓eVop & #opId↦esn1 & #opId⊒esn1 & #opId↪stnf1)".
  { iDestruct "He0" as (eV0) "[e0✓eV0 %eV0EV]". iCombine "⊒M@V0'' ⊒Ms@V0'' ⊒Mw@V0'' ⊒stf1s@Vsf1 ⊒dgds1@Vsf1 M●1
      Hγb' Hγul Hγd1 e0✓eV0 P1@V1' WCOMMIT ⊒Ms1@V1 HN AInv e0↪ainfo1 ⊒lcks1@Vsf1" as "RES".
    iDestruct (view_at_objective_iff _ V1' with "RES") as "RES".
    iDestruct (view_at_mono_2 _ V1' with "AU@V0''") as "AU@V1'"; [solve_lat|].
    iAssert (@{V1'} ⊒V1')%I with "[]" as "#⊒V1'@V1'"; [done|].
    iCombine "RES AU@V1' ⊒V1'@V1'" as "RES". rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].

    iIntros "((#⊒M@V0'' & #⊒Ms@V0'' & #⊒Mw@V0'' & #⊒stf1s@Vsf1 & #⊒dgds1@Vsf1 &
      M●1 & Hγb' & Hγul & Hγd1 & #e0✓eV0 & P1@V1' & WCOMMIT & #⊒Ms1@V1 & #HN & #AInv & e0↪ainfo1 & #⊒lcks1@Vsf1) & AU & #⊒V1')".
    iDestruct (view_at_mono_2 _ V1' with "⊒stf1s@Vsf1") as "⊒stf1s@V1'"; [solve_lat|].
    iDestruct (view_at_mono_2 _ V1' with "⊒dgds1@Vsf1") as "⊒dgds1@V1'"; [solve_lat|].
    iDestruct (view_at_mono_2 _ V1' with "⊒M@V0''") as "⊒M@V1'"; [solve_lat|].
    iDestruct (OmoEview_union_obj with "⊒M@V1' ⊒dgds1@V1'") as "⊒dgds1'@V1'".
    iDestruct (OmoEview_union_obj with "⊒dgds1'@V1' ⊒stf1s@V1'") as "⊒M1@V1'".

    iMod "AU" as (????) "[>M●1' [_ Commit]]".
    iDestruct (OmoAuth_agree with "M●1 M●1'") as %(<- & <- & <- & <-). iCombine "M●1 M●1'" as "M●1".
    iMod (OmoAuth_insert_last with "M●1 ⊒M1@V1' WCOMMIT []") as
      "(M●1 & #⊒M1'@V1' & #opId↦esn1 & #opId✓eVop & #opId↪stnf1 & WCOMMIT)".
    { have ? : step opId eVop stf1 stnf1; [|iPureIntro; split_and!; try done].
      eapply arc_step_StrongDrop_last; try done; [|solve_lat]. subst eVop M1. simpl. set_solver-. }
    iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ (length Es1) ({[length Es1]} ∪ Ms') with "M●1 [] opId✓eVop")
      as "[M●1 #opId⊒esn1]"; [set_solver-|iFrame "⊒Ms1@V1"|].
    iDestruct (OmoHbToken_finish with "M●1") as "[M●1 M●1']".

    iDestruct (view_at_mono_2 _ V1' with "⊒Mw@V0''") as "⊒Mw@V1'"; [solve_lat|].
    iDestruct (view_at_mono_2 _ V1' with "⊒lcks1@Vsf1") as "⊒lcks1@V1'"; [solve_lat|].
    iDestruct (OmoEview_union_obj with "⊒Mw@V1' ⊒lcks1@V1'") as "⊒Mw'@V1'".

    iMod ("Commit" $! true V1' _ _ _ M1 with "[$⊒V1' $M●1' $P1@V1' $WCOMMIT Hγb' Hγul Hγd1 e0↪ainfo1]") as "HΦ".
    { subst M1. iSplitR; [iPureIntro; split_and!; try done; set_solver-|]. iSplitL; [|iPureIntro; split_and!; try done; by eexists].
      do 14 iExists _. iExists opId. repeat iExists _. iFrame "HN AInv ⊒M1'@V1' ⊒Ms@V0'' ⊒Mw'@V1' e0✓eV0 opId✓eVop e0↪ainfo1".
      subst ainfo1. simpl. iFrame "Hγb' Hγul Hγd1". iSplit.
      - iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. solve_lat.
      - iPureIntro. split_and!; try done; [set_solver-|by eexists|set_solver-|].
        replace (∅ ∪ ulcks1) with ulcks1 by set_solver-. rewrite elem_of_subseteq. intros.
        apply SeenUnlock1 in H. clear eVEV. des; [set_solver +H|].
        rewrite EQsarc1 lookup_singleton_Some in H. destruct H as [<- <-]. set_solver +H0 SubainfoMw. }

    iModIntro. iFrame "HΦ M●1 opId✓eVop opId↦esn1 opId⊒esn1 opId↪stnf1". }

  rewrite !view_at_objective_iff.

  iMod (CWMono_insert_last_last (wr_event (length omo1)) with "Hγm1 M●1 Ms●1 opId↦esn1")
    as "(Hγm1 & #MONO✓opId & M●1 & Ms●1)".
  { by rewrite lookup_omo_wr_event omo_append_w_write_op omo_write_op_length lookup_app_1_eq. }
  { by rewrite omo_append_w_length /= Nat.add_sub. }

  iAssert (AllStrongsInner γg γes γs1 γss γm (length (omo_write_op omos1)) (length Es1))%I with "[-]" as "#NewStrongInner".
  { iExists opId,stnf1,eVsn1. subst stnf1. rewrite eVsn1EV size_empty.
    iFrame "opId↦esn1 opId⊒esn1 opId↪stnf1 esn1✓eVsn1 MONO✓opId". iSplit; [done|].
    rewrite -omo_write_op_length. destruct (length omos1) eqn:Hlen; [done|]. rewrite -Hlen. clear Hlen n.
    rewrite last_lookup -omo_write_op_length in LASTesf1.
    replace (Init.Nat.pred (length omos1)) with (length omos1 - 1) in LASTesf1 by lia.
    iDestruct (big_sepL_lookup with "AllStrongs1") as (ef1 stf1' eVsf1')
      "(ef1↦esf1 & _ & ef1↪stf1' & esf1✓eVsf1' & _ & %eVsf1'EV & _)"; [exact LASTesf1|].
    iDestruct (OmoEinfo_agree with "esf1✓eVsf1 esf1✓eVsf1'") as %<-.
    rewrite eVsf1EV /= in eVsf1'EV. inversion eVsf1'EV.
    have EQsz : size stf1.1.1.1 = size stf1'.1.1.1 by lia. clear H0.

    iDestruct (OmoAuth_OmoCW_l with "M●1 ef1↦esf1") as %[eVf1 HeVf1].
    iDestruct (OmoEinfo_get with "M●1") as "#ef1✓eVf1"; [exact HeVf1|].
    iAssert (⌜ opId ≠ ef1 ⌝)%I with "[-]" as %NEQef1.
    { iIntros "%EQef1". subst ef1. iDestruct (OmoCW_agree_1 with "opId↦esn1 ef1↦esf1") as %[_ <-].
      rewrite -lookup_omo_wr_event in LASTesf1. eapply lookup_omo_event_valid in LASTesf1; [|done].
      rewrite lookup_lt_is_Some in LASTesf1. lia. }
    iDestruct (OmoLt_get_append_w with "M●1 ef1✓eVf1") as "#ef1<opId"; [done|].

    iExists omos1,ef1,esf1,eVop,eVsf1,stf1'. iFrame "Ms◯1 ef1↦esf1 opId✓eVop esf1✓eVsf1 ef1↪stf1' ef1<opId".
    iPureIntro. split_and!; try done; [by rewrite eVsf1EV EQsz|by rewrite -EQsz EQstf1 size_singleton|].
    right. rewrite -EQsz EQstf1 size_singleton. split; [lia|]. exists e,true. done. }

  iDestruct (AllEvents_after_strong_write_event with "AllEvents1 M●1 opId↦esn1 opId⊒esn1 MONO✓opId") as "#AllEvents1'"; [by destruct omos1|done|].

  iMod ("Hclose" with "[-HΦ]") as "_".
  { repeat iExists _. iFrame "HN M●1 Ms●1 Mw●1 Hγsa1 Hγwa1 Hγb1 Hγm1". rewrite omo_append_w_write_op.
    do 4 iExists _. iExists stnf1,(length Es1),ewf1,eVsn1,eVwf1. iExists 0,zwf1,Vm1,Vwf1,Vp1,(1/2)%Qp,(1/2)%Qp.
    iExists qu1,(1/2)%Qp,upds1,dgds1',lcks1',ulcks1.
    apply (dom_same _ _ _ ainfo1) in Hwarc1e0 as EQdomwarc1. rewrite -EQdomwarc1 lookup_insert Qp.half_half.
    iFrame "AllEvents1' AllWeaks1 omos↦1 omow↦1 Hγu1 Hγd1' Hγl1' Hγul1 esn1✓eVsn1 ewf1✓eVwf1 ⊒stf1w@Vwf1 ⊒stf1s@Vsf1
      ⊒upds1@Vwf1 ⊒ulcks1@Vwf1". destruct ty1; last first.
    { (* Weak counter cannot be in locked state *)
      iDestruct "Hty1" as %(_ & _ & (e' & ainfo' & _ & He' & EQSW) & _).
      rewrite EQsarc1 lookup_singleton_Some in He'. destruct He' as [<- <-]. rewrite Hainfo2 in EQSW. done. }
    iDestruct "Hty1" as "[_ Hty1]". iFrame "Hty1". iSplitL; last iSplitL; last iSplitL.
    - iApply big_sepL_snoc. iFrame "AllStrongs1 NewStrongInner".
    - iApply big_sepL_forall. iIntros "%i %ew %Hew".
      iDestruct (big_sepL_lookup with "AllLocks1") as (eVw z) "[ew↦eVw [%eVwEV %COND]]"; [exact Hew|].
      iExists eVw,z. iFrame "ew↦eVw". iPureIntro. split; [done|]. intros.
      apply COND in H. destruct H as [H|H]; left; [set_solver +H|].
      destruct H as (e' & ainfo' & He' & ewIN).
      rewrite EQsarc1 lookup_singleton_Some in He'. destruct He' as [<- <-].
      set_solver +ewIN SubainfoMw.
    - iRight. iRight. done.
    - iPureIntro. eapply (warc_update_snoc_1 _ _ _ ainfo1 _ _ eVop sarc1 sarc1') in Hwarc1e0 as H; try done; last first.
      { subst eVop. rewrite /= dom_delete_L. set_solver-. } { by apply delete_subseteq. } { subst ainfo1. solve_lat. } { subst ainfo1. done. }
      subst sarc1'. rewrite last_snoc EQsarc1' eVsn1EV.
      have LeainfoV1 : ainfo.1.1.1.2 ⊑ V1 by clear -LeV0'V0'' LeV0''V1; solve_lat.
      eapply (warc_update_2 _ _ _ ainfo1 V1') in Hwarc1e0 as H0; try done; [|subst ainfo1;solve_lat]. clear eVEV. des. split_and!; try done.
      + by rewrite -EQdomwarc1 in H4.
      + by rewrite EQsarc1 delete_singleton -EQdomwarc1 in H5.
      + rewrite omo_append_w_write_op lookup_app_l; [done|]. apply lookup_lt_Some in HInitWrite1. done.
      + by rewrite last_snoc.
      + by rewrite /ArcAlive Forall_app Forall_singleton.
      + apply EventIdValid_update; [done|]. simpl. apply VALM in eM. rewrite lookup_lt_is_Some in eM. done.
      + rewrite H0 map_fold_empty. replace ((Vbs1 ⊔ V1) ⊔ Vbw1) with ((Vbs1 ⊔ Vbw1) ⊔ V1) by solve_lat.
        rewrite EQsarc1 map_fold_singleton_view_join_total {1}/view_join_total in LeVbs1Vbw1.
        clear -LeVbs1Vbw1 LeVs1Vm1 LeainfoV1. solve_lat.
      + subst stnf1. simpl. solve_lat.
      + unfold SeenUpgrade. intros. destruct (decide (e0 = length E1)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H9. inversion H9. subst eV0. done.
        * rewrite lookup_app_1_ne in H9; [|done]. apply SeenUpgrade1 in H9. destruct (eV0.(type)); try done.
          destruct H9 as [H9|H9]; [by left|]. right. destruct H9 as (e' & ainfo' & He' & e'IN).
          destruct (decide (e' = 0)) as [->|NEQ'].
          -- rewrite Hwarc1e0 in He'. inversion He'. subst ainfo'. exists 0,ainfo1.
             rewrite lookup_insert. split; [done|]. set_solver.
          -- exists e',ainfo'. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
      + unfold SeenDowngrade. intros. destruct (decide (e0 = length E1)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H9. inversion H9. subst eV0. done.
        * rewrite lookup_app_1_ne in H9; [|done]. apply SeenDowngrade1 in H9. destruct (eV0.(type)); try done.
          destruct H9 as [H9|H9]; left; [by set_solver +H9|]. destruct H9 as (e' & ainfo' & He' & e'IN).
          rewrite EQsarc1 lookup_singleton_Some in He'. destruct He' as [<- <-]. set_solver +e'IN SubainfoM.
      + unfold SeenUnlock. intros. apply SeenUnlock1 in H9. destruct H9 as [e0IN|(e' & ainfo' & He' & e0IN)]; left; [set_solver +e0IN|].
        rewrite EQsarc1 lookup_singleton_Some in He'. destruct He' as [<- <-]. set_solver +SubainfoMw e0IN.
      + rewrite /StlistValid Forall_app Forall_singleton. split; [done|]. subst stnf1. done.
      + rewrite H0 /=. solve_lat. }

  iModIntro. wp_pures. wp_apply (wp_acq_fence with "⊒Vm1"); [solve_ndisj|]. iClear "⊒Vm1". iIntros "#⊒Vm1".
  iCombine "⊒V1 ⊒Vm1" as "⊒V1'". rewrite monPred_in_view_op. iDestruct (view_at_elim with "⊒V1' HΦ") as "HΦ". wp_pures. by iApply "HΦ".
Qed.

Lemma try_unwrap_full_spec :
  try_unwrap_full_spec' code.try_unwrap_full ArcInv StrongArc FakeArc.
Proof.
  intros N DISJ l l' tid γg q M e V0 P1 P2. iIntros "%PasFrac #⊒V0 SArc P1 l'↦" (Φ) "AU".
  iDestruct "SArc" as (??????????) "(%&%&%&%&%&%& #HN & #AInv & #⊒M & #⊒Ms & #⊒Mw & #e✓eV & #⊒ainfo & Hγb & e↪ainfo &
    (-> & %Hainfo2 & %eM & %eVEV & %SubainfoM & %SubainfoMw))".
  wp_lam. wp_bind (casᵃᶜ(_,_,_))%E.

  (* Inv access 1 *)
  iInv "AInv" as "H" "Hclose".
  iDestruct "H" as (?? γs1 ???????) "(%&%&%& %sarc1 & %warc1 & %qsa1 & %qwa1 & %alive1 & %E1 & %Es1 & %Ew1 & %omo1 & %omos1 &
    %omow1 & %stlist1 & %mos1 & %mow1 & %Mono1 & >HN' & >M●1 & >Ms●1 & >Mw●1 & >Hγsa1 & >Hγwa1 & >Hγb1 & >Hγm1 & Alive1)".
  gname_agree with "HN HN'". iClear "HN'".
  iDestruct (ghost_var_agree with "Hγb Hγb1") as %<-.

  iDestruct (OmoEview_update with "M●1 ⊒M ⊒Mw") as (Mw') "(M●1 & #⊒Mw' & M⊢Mw' & %SubMwMw')".
  iDestruct (OmoEview_update with "M●1 ⊒M ⊒Ms") as (Ms') "(M●1 & #⊒Ms' & M⊢Ms' & %SubMsMs')".
  iCombine "⊒V0 ⊒ainfo" as "⊒V0'". rewrite monPred_in_view_op. set V0' := V0 ⊔ ainfo.1.1.1.2.
  iCombine "⊒M ⊒Ms ⊒Mw ⊒ainfo ⊒Mw' P1" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0'") as (V0'')
    "(#⊒V0'' & %LeV0'V0'' & (#⊒M@V0'' & #⊒Ms@V0'' & #⊒Mw@V0'' & #⊒ainfo@V0'' & #⊒Mw'@V0'' & P1@V0''))".

  iDestruct "Alive1" as (Vbs1 Vbw1 ty1 uf1 stf1 esf1 ewf1 eVsf1 eVwf1 nsf1) "(%zwf1 & %Vsf1 & %Vwf1 & %Vp1 & %qsa1a & %qsa1b & %qu1 & %qd1 & %upds1 &
    %dgds1 & %lcks1 & %ulcks1 & >#AllEvents1 & >#AllStrongs1 & >#AllWeaks1 & >omos↦1 & >omow↦1 & >Hγu1 & >Hγd1 & >Hγl1 & >Hγul1 &
    >#AllLocks1 & [>#⊒upds1@Vwf1 >#⊒ulcks1@Vwf1] & >#esf1✓eVsf1 & >#ewf1✓eVwf1 & Hnsf1 & P2 & Hty1 & >#⊒stf1s@Vsf1 & >#⊒stf1w@Vwf1 & >Pures)".
  iDestruct "Pures" as %(Subuf1 & LASTesf1 & LASTewf1 & eVsf1EV & eVwf1EV & Hqsa1 & Hqwa1 & VALsarc1 & VALwarc1 & VALsarcwarc1 & SeenClone1 &
    SeenWeakClone1 & HInitWrite1 & LASTstf1 & DOMsarc1 & DOMwarc1 & EQqsa1 & Alive1 & VALeid1 & LeVbs1Vbw1 & GeVsf1 & GeVwf1 &
    SeenUpgrade1 & SeenDowngrade1 & SeenUnlock1 & LEsarc1 & LEwarc1 & VALstlist1 & LeVsf1 & EQnsf1).
  iDestruct (OmoAuth_wf with "M●1") as %[OMO_GOOD1 _].
  iDestruct (OmoSnapOmo_get with "Ms●1") as "#Ms◯1".
  iDestruct (OmoAuth_wf with "Ms●1") as %[OMO_GOODs1 _].
  iDestruct (OmoAuth_omo_nonempty with "Ms●1") as %Nomos1.
  eapply omo_stlist_length in OMO_GOOD1 as EQlenST1.
  iMod (rel_objectively_intro (⊒∅) tid with "[]") as "#⊒∅"; [by iApply objective_objectively; iApply monPred_in_bot|].

  wp_apply (append_only_loc_cas_only_cas with "[$Ms●1 $⊒Ms' $omos↦1 $⊒V0'']"); try done; [solve_ndisj|].
  iIntros (b1 es1 gens1 vs1 Vs1 V1 mos1' omos1' eVs1 eVsn1)
    "(Pures & #MAXes1 & #es1✓eVs1 & #esn1✓eVsn1 & Ms●1 & #⊒V1 & #⊒Ms1@V1 & omos↦1 & CASE)".
  iDestruct "Pures" as %(Eqgens1 & eVs1EV & LeV0''V1).
  iDestruct "CASE" as "[(Pures & _ & #es1=esn1 & RCOMMIT) | [Pures sVs1]]".
  { (* CAS failed, commit [UnwrapFail] event *)
    iDestruct "Pures" as %(-> & NEQvs1 & -> & Homos1' & eVsn1EV & eVsn1SYNC).

    set ainfo' := (ainfo.1.1.1.1, ainfo.1.1.1.2 ⊔ V1, ainfo.1.1.2, ainfo.1.2, cas_only).
    set sarc1' := <[e := ainfo']> (delete e sarc1).
    iDestruct (ghost_map_lookup with "Hγsa1 e↪ainfo") as %Hsarc1e.
    iMod (ghost_map_delete with "Hγsa1 e↪ainfo") as "Hγsa1".
    iMod (ghost_map_insert e ainfo' with "Hγsa1") as "[Hγsa1 e↪ainfo]"; [by apply lookup_delete|].

    have LeV0V1 : V0 ⊑ V1 by solve_lat.
    set opId := length E1.
    set M1 : eView := {[opId]} ∪ M.
    set eVop := mkOmoEvent (UnwrapFail e) V1 M1.

    (* Commit position: largest generation
        among events in current eView and corresponding event of the strong count that we've just read *)
    iDestruct (big_sepL_lookup with "AllStrongs1") as (e1 st1 eVs1')
      "(e1↦es1 & e1⊒es1 & e1↪st1 & es1✓eVs1' & MONO✓e1 & %eVs1'EV & Hgens1)"; [exact Eqgens1|].
    iDestruct (OmoEinfo_agree with "es1✓eVs1 es1✓eVs1'") as %<-.
    rewrite eVs1EV /= in eVs1'EV. inversion eVs1'EV. subst vs1.
    iDestruct (OmoAuth_OmoCW_l' with "M●1 e1↦es1") as %[eidx1 Heidx1].
    set gen1 := gen_of eidx1. (* candidate #1 *)

    iDestruct (OmoEview_latest_elem with "⊒M") as (e2) "[MAXe2 %e2IN]".
    iDestruct (OmoAuth_OmoEview with "M●1 ⊒M") as %VALM.
    apply VALM in e2IN as He2. eapply lookup_omo_surjective in He2 as Heidx2; [|done].
    destruct Heidx2 as [eidx2 Heidx2].
    set gen2 := gen_of eidx2. (* candidate #2 *)

    set gen := gen1 `max` gen2.
    have LEgen1gen : gen1 ≤ gen by lia.
    iAssert (⌜ size st1.1.1.1 ≠ 0 ⌝ ∗ ((⌜ gens1 = length omos1 - 1 ⌝) ∨ (∃ e1' es1' eidx1', OmoCW γg γes e1' es1' ∗
      ⌜ omo_write_op omos1 !! (gens1 + 1)%nat = Some es1' ∧ lookup_omo omo1 eidx1' = Some e1' ∧ gen < gen_of eidx1' ⌝)))%I with "[-]" as "[%NZst1 #UBgen]".
    { destruct (decide (gens1 = length omos1 - 1)) as [->|NEQ].
      { iSplit; [|by iLeft]. iIntros "%Zsz".
        replace (length omos1 - 1) with (Init.Nat.pred (length omos1)) in Eqgens1 by lia.
        rewrite omo_write_op_length -last_lookup LASTesf1 in Eqgens1. inversion Eqgens1. subst es1.
        iDestruct (OmoEinfo_agree with "esf1✓eVsf1 es1✓eVs1") as %<-.
        rewrite eVsf1EV in eVs1EV. inversion eVs1EV. subst nsf1 Vs1. rewrite Zsz in H0.
        have SZstf1 : size stf1.1.1.1 = 0 by lia.
        apply size_empty_inv in SZstf1. fold_leibniz. rewrite SZstf1 in DOMsarc1.
        apply elem_of_dom_2 in Hsarc1e. rewrite DOMsarc1 in Hsarc1e. done. }

      have [es1' Hes1'] : is_Some (omo_write_op omos1 !! (gens1 + 1)%nat).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Eqgens1. rewrite omo_write_op_length in NEQ. lia. }
      iDestruct (big_sepL_lookup with "AllStrongs1") as (e1' st1' eVs1')
        "(e1'↦es1' & e1'⊒es1' & e1'↪st1' & es1'✓eVs1' & MONO✓e1' & %eVs1'EV' & Hgens1')"; [exact Hes1'|].
      replace (gens1 + 1) with (S gens1) by lia.
      iDestruct "Hgens1'" as (omos1'' e1'' es1'' eV1' eVs1'' st1'')
        "(Ms◯1' & e1''↦es1'' & e1'✓eV1' & es1''✓eVs1'' & e1''↪st1'' & _ & (%Hes1'' & %eVs1''EV & %NZst1'' & %CASE))".
      iDestruct (OmoAuth_OmoSnapOmo with "Ms●1 Ms◯1'") as %PREFIXomos1.
      replace (S gens1 - 1) with gens1 in Hes1'' by lia.
      rewrite -lookup_omo_wr_event in Hes1''.
      eapply omo_prefix_lookup_Some in Hes1''; [|exact PREFIXomos1].
      rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op Eqgens1 in Hes1''. inversion Hes1''. subst es1''.
      iDestruct (OmoCW_agree_2 with "e1↦es1 e1''↦es1''") as %[_ <-].
      iDestruct (OmoSnap_agree with "e1↪st1 e1''↪st1''") as %<-. iSplit; [done|]. iRight.

      iDestruct (OmoAuth_OmoCW_l' with "M●1 e1'↦es1'") as %[eidx1' Heidx1'].
      iDestruct (OmoLe_get _ _ _ _ _ _ (wr_event gens1) (wr_event (gens1 + 1)) with "Ms●1") as "#es1≤es1'".
      { by rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op. }
      { by rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op. } { simpl. lia. }
      iDestruct (CWMono_acc with "Hγm1 MONO✓e1 MONO✓e1' e1↦es1 e1'↦es1' es1≤es1'") as "#e1≤e1'".
      iDestruct (OmoLe_Le with "M●1 e1≤e1'") as %LEgen; [done|done|].

      destruct (decide (gen_of eidx1 = gen_of eidx1')) as [EQgen|NEQgen].
      { (* Contradiction. Generations of two events of adjacent strong count messages cannot be the same *)
        iDestruct (OmoEq_get with "M●1") as "#e1=e1'"; [exact Heidx1|exact Heidx1'|done|].
        iDestruct (OmoSnap_agree' with "e1↪st1 e1'↪st1' e1=e1'") as %<-. destruct CASE as [[EQ _]|[EQ _]]; lia. }
      have LTgen : gen_of eidx1 < gen_of eidx1' by lia.

      destruct (le_lt_dec gen2 gen1) as [LEgen21|LTgen12].
      { iExists e1',es1',eidx1'. iFrame "e1'↦es1'".
        iPureIntro. replace (S gens1) with (gens1 + 1) by lia. split_and!; try done. lia. }

      iAssert ( (∃ es2, OmoCW γg γes e2 es2 ∗ OmoHb γg γes e2 es2 ∗ CWMonoValid γm e2)
              ∨ SeenPrevStrong γg γes (omo_write_op omos1) e2)%I with "[-]" as "#CASE".
      { destruct He2 as [eV2 HeV2]. iDestruct (big_sepL_lookup with "AllEvents1") as "Inner"; [exact HeV2|].
        destruct (eV2.(type)); try (by iLeft); try (by iRight). }
      iDestruct "CASE" as "[(%es2 & e2↦es2 & e2⊒es2 & MONO✓e2)|He2]".
      - iDestruct (OmoHb_HbIncluded with "e2⊒es2 M⊢Ms'") as %es2Ms'; [done|].
        iDestruct (big_sepS_elem_of with "MAXes1") as "es2≤es1"; [exact es2Ms'|].
        iDestruct (CWMono_acc with "Hγm1 MONO✓e2 MONO✓e1 e2↦es2 e1↦es1 es2≤es1") as "#e2≤e1".
        iDestruct (OmoLe_Le with "M●1 e2≤e1") as %LE; [done|done|]. lia.
      - iDestruct "He2" as "[(%ef1 & %esf1' & %esf1eq & ef1≤e2 & esf1=esf1eq & ef1↦esf1 & e2⊒esf1eq & %LASTesf1')|
          (%el1 & %er1 & %esl1 & %esl1eq & %esr1 & %gensl1 & el1≤e2 & e2<er1 & esl1=esl1eq & el1↦esl1 & er1↦esr1 & e2⊒esl1eq & [%Hesl1 %Hesr1])]".
        + rewrite LASTesf1 in LASTesf1'. inversion LASTesf1'. subst esf1'. clear LASTesf1'.
          rewrite last_lookup -omo_write_op_length in LASTesf1.
          replace (Init.Nat.pred (length omos1)) with (length omos1 - 1) in LASTesf1 by lia.
          iDestruct (OmoHb_HbIncluded with "e2⊒esf1eq M⊢Ms'") as %esf1eqMs'; [done|].
          iDestruct (big_sepS_elem_of with "MAXes1") as "esf1eq≤es1"; [exact esf1eqMs'|].
          iDestruct (OmoEq_Le_trans with "esf1=esf1eq esf1eq≤es1") as "esf1≤es1".
          iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event (length omos1 - 1)) (wr_event gens1) with "Ms●1 esf1≤es1") as %LE;
          try (by rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op).
          simpl in LE. apply lookup_lt_Some in Eqgens1. rewrite -omo_write_op_length in Eqgens1. lia.
        + destruct (le_lt_dec gensl1 gens1) as [LE|LT].
          * iDestruct (OmoLe_get _ _ _ _ _ _ (wr_event (gensl1 + 1)) (wr_event (gens1 + 1)) with "Ms●1") as "#esr1≤es1'";
            try (by rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op); [simpl; lia|].
            iDestruct (big_sepL_lookup with "AllStrongs1") as (er1' str1 eVsr1) "(er1'↦esr1 & _ & _ & _ & MONO✓er1 & _)"; [exact Hesr1|].
            iDestruct (OmoCW_agree_2 with "er1↦esr1 er1'↦esr1") as %[_ <-].
            iDestruct (CWMono_acc with "Hγm1 MONO✓er1 MONO✓e1' er1↦esr1 e1'↦es1' esr1≤es1'") as "#er1≤e1'".
            iDestruct (OmoLt_Le_trans with "e2<er1 er1≤e1'") as "e2<e1'".
            iDestruct (OmoLt_Lt with "M●1 e2<e1'") as %LT; [done|done|].
            iExists e1',es1',eidx1'. iFrame "e1'↦es1'". iPureIntro. replace (S gens1) with (gens1 + 1) by lia. split_and!; try done. lia.
          * iDestruct (OmoHb_HbIncluded with "e2⊒esl1eq M⊢Ms'") as %esl1eqMs'; [done|].
            iDestruct (big_sepS_elem_of with "MAXes1") as "esl1eq≤es1"; [exact esl1eqMs'|].
            iDestruct (OmoEq_Le_trans with "esl1=esl1eq esl1eq≤es1") as "esl1≤es1".
            iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event gensl1) (wr_event gens1) with "Ms●1 esl1≤es1") as %LE;
            try (by rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op). simpl in LE. lia. }

    iDestruct (OmoAuth_OmoEinfo with "M●1 e✓eV") as %HeV.
    iDestruct (OmoAuth_OmoEinfo' with "M●1 e✓eV") as %[eidx Heidx].
    have eINdom : e ∈ dom sarc1 by apply elem_of_dom_2 in Hsarc1e.
    specialize (strong_arc_persist e eidx eV _ _ _ _ _ OMO_GOOD1 Heidx HeV eVEV eINdom VALsarcwarc1) as Hstlist1.

    iAssert (⌜ gen_of eidx ≤ gen1 ⌝)%I with "[-]" as %LEgene1.
    { iDestruct (big_sepL_lookup with "AllEvents1") as "Inner"; [exact HeV|]. des;
      rewrite eVEV; iDestruct "Inner" as (es) "(e↦es & e⊒es & MONO✓e)";
      (iDestruct (OmoHb_HbIncluded with "e⊒es M⊢Ms'") as %esMs'; [done|]);
      (iDestruct (big_sepS_elem_of with "MAXes1") as "es≤es1"; [exact esMs'|]);
      iDestruct (CWMono_acc with "Hγm1 MONO✓e MONO✓e1 e↦es e1↦es1 es≤es1") as "#e≤e1";
      iDestruct (OmoLe_Le with "M●1 e≤e1") as %LE; done. }

    iDestruct (OmoAuth_OmoSnap with "M●1 e1↪st1") as %Hst1; [done|].
    eapply Hstlist1 in Hst1 as eINst1; [|done].
    have SSub : {[e]} ⊂ st1.1.1.1.
    { have Sub : {[e]} ⊆ st1.1.1.1 by clear -eINst1; set_solver.
      destruct (decide (st1.1.1.1 = {[e]})) as [EQ|NEQ]; [|set_solver +Sub NEQ].
      apply (f_equal size) in EQ. rewrite size_singleton in EQ. rewrite EQ in NEQvs1. inversion NEQvs1. lia. }

    iAssert (∀ i st, ⌜ stlist1 !! i = Some st → gen_of eidx1 ≤ i → i ≤ gen → st1.1.1.1 = st.1.1.1 ⌝)%I with "[M●1 Ms●1 Hγm1]" as %EQst1.
    { iIntros (i st) "%Hst %LE1 %LE2". iInduction LE1 as [|i] "IH" forall (st LE2 Hst).
      - rewrite Hst1 in Hst. inversion Hst. subst st. done.
      - have [st' Hst'] : is_Some (stlist1 !! i) by rewrite lookup_lt_is_Some; apply lookup_lt_Some in Hst; lia.
        iDestruct ("IH" $! st' with "[] [] M●1 Ms●1 Hγm1") as %EQst1st'; [iPureIntro; lia|done|].
        have [e' He'] : is_Some (omo_write_op omo1 !! (i + 1)%nat).
        { apply lookup_lt_is_Some. rewrite -omo_write_op_length EQlenST1. apply lookup_lt_Some in Hst. lia. }
        replace (S i) with (i + 1) in Hst by lia. rewrite -lookup_omo_wr_event in He'.
        eapply lookup_omo_event_valid in He' as HeV'; [|done]. destruct HeV' as [eV' HeV'].
        eapply omo_write_op_step in OMO_GOOD1 as STEP; try done.

        iAssert (⌜ st1.1.1.1 = st.1.1.1 ⌝ ∨
          (∃ es', OmoCW γg γes e' es' ∗ OmoHb γg γes e' es' ∗ CWMonoValid γm e'))%I with "[]" as "#CASE".
        { inversion STEP; try (iLeft; iPureIntro; subst st; rewrite EQst1st'; done);
          (iDestruct (big_sepL_lookup with "AllEvents1") as "Inner"; [exact HeV'|]);
          rewrite EVENT; iRight; subst; iFrame "Inner". }
        iDestruct "CASE" as "[%|(%es' & e'↦es' & e'⊒es' & MONO✓e')]"; [done|].

        iDestruct (OmoAuth_OmoCW_r' with "Ms●1 e'↦es'") as %[seidx' Hseidx'].
        destruct (le_lt_dec (gen_of seidx') gens1) as [LE|LT].
        { (* Contradicting case *)
          iDestruct (OmoLe_get _ _ _ _ _ _ seidx' (wr_event gens1) with "Ms●1") as "#es'≤es1".
          { done. } { by rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op. } { simpl. done. }
          iDestruct (CWMono_acc with "Hγm1 MONO✓e' MONO✓e1 e'↦es' e1↦es1 es'≤es1") as "#e'≤e1".
          iDestruct (OmoLe_Le with "M●1 e'≤e1") as %LE'; [done|done|]. simpl in LE'. lia. }

        iDestruct "UBgen" as "[%|(%er1 & %esr1 & %eidxr1 & er1↦esr1 & (%Hesr1 & %Her1 & %LT'))]".
        { apply lookup_omo_lt_Some in Hseidx'. rewrite Homos1' omo_insert_r_length in Hseidx'. lia. }

        iDestruct (big_sepL_lookup with "AllStrongs1")
          as (er1' str1 eVsr1) "(er1'↦esr1 & _ & _ & _ & MONO✓er1 & _)"; [exact Hesr1|].
        iDestruct (OmoCW_agree_2 with "er1↦esr1 er1'↦esr1") as %[_ <-].
        iDestruct (OmoLe_get _ _ _ _ _ _ (wr_event (gens1 + 1)) seidx' with "Ms●1") as "#esr1≤es'".
        { by rewrite lookup_omo_wr_event Homos1' omo_insert_r_write_op. } { done. } { simpl. lia. }
        iDestruct (CWMono_acc with "Hγm1 MONO✓er1 MONO✓e' er1↦esr1 e'↦es' esr1≤es'") as "#er1≤e'".
        iDestruct (OmoLe_Le with "M●1 er1≤e'") as %LE; [done|done|]. simpl in *. lia. }

    have [st Hst] : is_Some (stlist1 !! gen).
    { rewrite lookup_lt_is_Some -EQlenST1. apply lookup_omo_lt_Some in Heidx1, Heidx2. lia. }
    eapply EQst1 in Hst as EQst1st; [|done|done]. rewrite EQst1st in SSub.

    iMod "AU" as (????) "[>M●1' [_ Commit]]".
    iDestruct (OmoAuth_agree with "M●1 M●1'") as %(<- & <- & <- & <-). iCombine "M●1 M●1'" as "M●1".
    iDestruct (view_at_mono_2 _ V1 with "⊒M@V0''") as "⊒M@V1"; [solve_lat|].
    iDestruct (OmoUB_into_gen with "M●1 MAXe2") as %MAXe2; [done|].
    apply (OmoUBgen_mono _ _ _ gen) in MAXe2 as MAXgen; [|lia].
    iMod (OmoAuth_insert_ro_gen with "M●1 ⊒M@V1 RCOMMIT []")
      as "(M●1 & #⊒M1@V1 & #opId↦esn1 & #opId↪st & #opId✓eVop & RCOMMIT)".
    { have ? : step opId eVop st st; [|done]. eapply arc_step_UnwrapFail; try done; set_solver-. }
    iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ (length Es1) ({[length Es1]} ∪ Ms') with "M●1 [] opId✓eVop") as "[M●1 #opId⊒esn1]".
    { set_solver-. } { iFrame "⊒Ms1@V1". }
    iDestruct (OmoHbToken_finish with "M●1") as "[M●1 M●1']".

    iAssert (OmoLe γg e1 opId)%I with "[-]" as "#e1≤opId".
    { have [egen Hegen] : is_Some (omo_read_op omo1 !! gen).
      { rewrite lookup_lt_is_Some -omo_read_op_length. apply lookup_omo_lt_Some in Heidx1, Heidx2. lia. }
      iApply (OmoLe_get _ _ _ _ _ _ eidx1 (ro_event gen (length egen)) with "M●1"); [..|simpl;lia].
      - eapply (lookup_omo_before_insert_r _ eidx1 _ _ (length E1)) in Hegen as Heidx1'. rewrite Heidx1'.
        rewrite decide_False; [done|]. unfold not. intros. rewrite H in Heidx1.
        rewrite lookup_omo_ro_event Hegen /= in Heidx1. apply lookup_lt_Some in Heidx1. lia.
      - rewrite lookup_omo_ro_event omo_insert_r_read_op. rewrite list_lookup_alter Hegen /= lookup_app_1_eq. done. }

    iAssert (⌜ gens1 = length omos1 - 1 ⌝ ∨ (∃ (e1' es1' : event_id), OmoCW γg γes e1' es1' ∗ OmoLt γg opId e1' ∗
        ⌜omo_write_op omos1 !! (gens1 + 1)%nat = Some es1'⌝))%I with "[-]" as "#UBopId".
    { iDestruct "UBgen" as "[%Hgens1|(%e1' & %es1' & %eidx1' & e1'↦es1' & (%Hes1' & %Heidx1' & %LTeidx1'))]"; [by iLeft|].
      have [egen Hegen] : is_Some (omo_read_op omo1 !! gen).
      { rewrite lookup_lt_is_Some -omo_read_op_length. apply lookup_omo_lt_Some in Heidx1, Heidx2. lia. }
      iDestruct (OmoLt_get _ _ _ _ _ _ (ro_event gen (length egen)) eidx1' with "M●1") as "#opId<e1'".
      { rewrite lookup_omo_ro_event omo_insert_r_read_op list_lookup_alter Hegen /= lookup_app_1_eq. done. }
      { eapply (lookup_omo_before_insert_r _ eidx1' _ _ (length E1)) in Hegen as Heidx1''. rewrite Heidx1''.
        rewrite decide_False; [done|]. unfold not. intros. rewrite H lookup_omo_ro_event Hegen /= in Heidx1'.
        apply lookup_lt_Some in Heidx1'. lia. } { done. }
      iRight. iExists e1',es1'. iFrame "e1'↦es1' opId<e1'". done. }

    iMod ("Commit" $! false V1 _ _ _ M1 with "[$⊒V1 $M●1' $⊒M1@V1 $RCOMMIT Hγb e↪ainfo $P1@V0'']") as "HΦ".
    { iSplitR; [iPureIntro; split_and!; try done; set_solver-|]. iSplitL.
      - repeat iExists _. iFrame "HN AInv e↪ainfo ⊒Ms@V0'' ⊒Mw@V0'' e✓eV". subst ainfo'. simpl. iFrame "Hγb". iSplit.
        + iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. clear -LeV0'V0'' LeV0''V1. solve_lat.
        + iPureIntro. split_and!; try done; clear -eM SubainfoM; set_solver.
      - iPureIntro. split_and!; try done. exists gen. split; [done|]. apply lookup_omo_lt_Some in Heidx1, Heidx2. lia. }

    iMod ("Hclose" with "[-l'↦ HΦ]") as "_".
    { iNext. repeat iExists _. iFrame "HN M●1 Ms●1 Mw●1 Hγwa1 Hγsa1 Hγb1 Hγm1". rewrite Homos1' omo_insert_r_write_op.
      repeat iExists _. iFrame "AllStrongs1 AllWeaks1 omos↦1 omow↦1 Hγu1 Hγd1 Hγl1 Hγul1 Hnsf1 P2 ⊒upds1@Vwf1 ⊒ulcks1@Vwf1
        esf1✓eVsf1 ewf1✓eVwf1 ⊒stf1s@Vsf1 ⊒stf1w@Vwf1". iSplitR; last iSplitR; last iSplitL.
      - iApply big_sepL_snoc. iFrame "AllEvents1". simpl.
        iDestruct "UBopId" as "[%Hgens1|(%e1' & %es1' & e1'↦es1' & opId<e1' & %Hes1')]".
        + iLeft. iExists e1,es1,(length Es1). iFrame "e1≤opId es1=esn1 e1↦es1 opId⊒esn1".
          rewrite Hgens1 in Eqgens1. replace (length omos1 - 1) with (Init.Nat.pred (length omos1)) in Eqgens1 by lia.
          rewrite omo_write_op_length -last_lookup in Eqgens1. done.
        + iRight. iExists e1,e1',es1,(length Es1),es1',gens1. iFrame "e1≤opId opId<e1' es1=esn1 e1↦es1 e1'↦es1' opId⊒esn1". done.
      - iApply big_sepL_forall. iIntros (i ew) "%Hew".
        iDestruct (big_sepL_lookup with "AllLocks1") as (eVw z) "[ew✓eVw [%eVwEV %COND]]"; [exact Hew|].
        iExists eVw,z. iFrame "ew✓eVw". iPureIntro. split; [done|].
        intros. apply COND in H. destruct H as [H|H]; [by left|].
        destruct H as (e' & ainfo'' & He' & e'IN). right. destruct (decide (e' = e)) as [->|NEQ].
        + rewrite Hsarc1e in He'. inversion He'. subst ainfo''.
          exists e,ainfo'. rewrite lookup_insert. split; [done|]. clear -e'IN. set_solver.
        + exists e',ainfo''. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
      - iApply (append_only_type_condition_update with "Hty1"); try done.
      - iPureIntro. eapply (sarc_update_snoc_1 _ _ _ ainfo' _ _ eVop) in Hsarc1e as H; try done; [|solve_lat].
        eapply (sarc_update_snoc_2 _ _ _ ainfo' _ _ _ eVop) in Hsarc1e as H0; try done. clear eVEV. des. split_and!; try done.
        + by rewrite omo_insert_r_write_op.
        + by rewrite /ArcAlive Forall_app Forall_singleton.
        + apply EventIdValid_update; [done|]. simpl. apply VALM in eM. rewrite lookup_lt_is_Some in eM. done.
        + rewrite H0. replace ((Vbs1 ⊔ V1) ⊔ Vbw1) with ((Vbs1 ⊔ Vbw1) ⊔ V1) by solve_lat.
          clear -LeVbs1Vbw1. solve_lat. }

    iModIntro. wp_pures. iDestruct "l'↦" as (?) "l'↦". wp_write. iApply "HΦ". iExists 2. iFrame "l'↦". done. }

  (* CAS success, commit [StrongDrop] event *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "sVs1" as (Vm1) "((%Hmos1' & -> & %eVsn1EV & %eVsn1SYNC & %LeVs1Vm1 & %NEqVs1Vm1 & %NLeV1Vs1 &
    %NEqV0''V1 & _) & _ & %LeVm1V1 & WCOMMIT)".

  set sarc1' := delete e sarc1.
  iDestruct (ghost_map_lookup with "Hγsa1 e↪ainfo") as %Hsarc1e.
  iMod (ghost_map_delete with "Hγsa1 e↪ainfo") as "Hγsa1".

  replace (length omos1 - 1) with (Init.Nat.pred (length omos1)) in Eqgens1 by lia.
  rewrite omo_write_op_length -last_lookup LASTesf1 in Eqgens1. inversion Eqgens1. subst es1. clear Eqgens1.
  iDestruct (OmoEinfo_agree with "esf1✓eVsf1 es1✓eVs1") as %<-.
  rewrite eVsf1EV in eVs1EV. inversion eVs1EV. subst nsf1 Vs1. rewrite H0.
  have SZstf1 : size stf1.1.1.1 = 1 by lia. clear H0.
  have EQstf1 : stf1.1.1.1 = {[e]}.
  { apply size_1_elem_of in SZstf1 as [x EQstf1]. fold_leibniz.
    apply elem_of_dom_2 in Hsarc1e. rewrite DOMsarc1 EQstf1 elem_of_singleton in Hsarc1e. subst x. done. }
  have EQsarc1' : sarc1' = ∅.
  { apply map_size_empty_inv. apply (f_equal size) in DOMsarc1. rewrite SZstf1 size_dom in DOMsarc1.
    rewrite map_size_delete Hsarc1e DOMsarc1. done. }

  rewrite SZstf1. iDestruct "Hnsf1" as "(P1@Vp1 & (P1@Vsf1 & #⊒dgds1@Vsf1 & #⊒lcks1@Vsf1) & #He0 & e0↪ainfo & Hγb' & Hγul & ->)".
  (* FIXME: The following replaces ((1 / 2)%Qp, Vp1, ∅, ∅, cas_only) into ainfo1, which is incorrect. *)
  (* set ainfo1 := ((1/2)%Qp, ainfo.1.1.1.2 ⊔ V1, ∅, ∅, cas_only). *)
  have [ainfo1 Hainfo1] : ∃ (ainfo1 : ainfo_type), ainfo1 = ((1/2)%Qp, ainfo.1.1.1.2 ⊔ V1, ∅, ∅, cas_only) by eexists.
  set warc1' := <[0:=ainfo1]> (delete 0 warc1).
  set dgds1' := dgds1 ∪ M.
  set lcks1' := lcks1 ∪ Mw.
  iDestruct (ghost_map_lookup with "Hγwa1 e0↪ainfo") as %Hwarc1e0.
  iMod (ghost_map_delete with "Hγwa1 e0↪ainfo") as "Hγwa1".
  iMod (ghost_map_insert 0 ainfo1 with "Hγwa1") as "[Hγwa1 e0↪ainfo1]"; [by rewrite lookup_delete|].
  iMod (ghost_var_update dgds1' with "Hγd1") as "[Hγd1 Hγd1']".
  iMod (ghost_var_update lcks1' with "Hγl1") as "[Hγl1 Hγl1']".

  rewrite EQstf1 in DOMsarc1. apply dom_singleton_inv_L in DOMsarc1 as [x EQsarc1].
  rewrite EQsarc1 lookup_singleton in Hsarc1e. inversion Hsarc1e. subst x.
  rewrite EQsarc1 map_fold_singleton_frac_sum /frac_sum /= in Hqsa1.

  iDestruct (view_at_mono_2 _ V1 with "⊒stf1s@Vsf1") as "⊒stf1s@V1"; [solve_lat|].
  iDestruct (view_at_mono_2 _ V1 with "⊒dgds1@Vsf1") as "⊒dgds1@V1"; [solve_lat|].
  iDestruct (view_at_mono_2 _ V1 with "⊒M@V0''") as "⊒M@V1"; [solve_lat|].
  iDestruct (OmoEview_union_obj with "⊒M@V1 ⊒dgds1@V1") as "⊒dgds1'@V1".
  iDestruct (OmoEview_union_obj with "⊒dgds1'@V1 ⊒stf1s@V1") as "⊒M1@V1".
  iDestruct (OmoAuth_OmoEview with "M●1 ⊒M") as %VALM.

  have LeV0V1 : V0 ⊑ V1 by clear -LeV0'V0'' LeV0''V1; solve_lat.
  set opId := length E1.
  (* FIXME: Below command goes wrong *)
  (* set M1 : eView := {[opId]} ∪ (M ∪ stf1.1.2 ∪ dgds1). *)
  have [M1 HM1] : ∃ (M1 : eView), M1 = {[opId]} ∪ (M ∪ dgds1 ∪ stf1.1.2) by eexists.
  set eVop := mkOmoEvent (StrongDrop e true) V1 M1.
  set stnf1 : arc_state := ((∅, stf1.1.1.2, stf1.1.2), stf1.2).

  iMod "AU" as (????) "[>M●1' [_ Commit]]".
  iDestruct (OmoAuth_agree with "M●1 M●1'") as %(<- & <- & <- & <-). iCombine "M●1 M●1'" as "M●1".
  iMod (OmoAuth_insert_last with "M●1 ⊒M1@V1 WCOMMIT []") as
    "(M●1 & #⊒M1'@V1 & #opId↦esn1 & #opId✓eVop & #opId↪stnf1 & WCOMMIT)".
  { have ? : step opId eVop stf1 stnf1; [|done]. eapply arc_step_StrongDrop_last; try done; [|solve_lat].
    subst eVop M1. simpl. set_solver-. }
  iMod (OmoHb_new_2 _ _ _ _ _ _ _ _ (length Es1) ({[length Es1]} ∪ Ms') with "M●1 [] opId✓eVop")
    as "[M●1 #opId⊒esn1]"; [set_solver-|iFrame "⊒Ms1@V1"|].
  iDestruct (OmoHbToken_finish with "M●1") as "[M●1 M●1']".

  iMod (CWMono_insert_last_last (wr_event (length omo1)) with "Hγm1 M●1 Ms●1 opId↦esn1")
    as "(Hγm1 & #MONO✓opId & M●1 & Ms●1)".
  { by rewrite lookup_omo_wr_event omo_append_w_write_op omo_write_op_length lookup_app_1_eq. }
  { by rewrite omo_append_w_length /= Nat.add_sub. }

  iAssert (AllStrongsInner γg γes γs1 γss γm (length (omo_write_op omos1)) (length Es1))%I with "[-]" as "#NewStrongInner".
  { iExists opId,stnf1,eVsn1. subst stnf1. rewrite eVsn1EV size_empty.
    iFrame "opId↦esn1 opId⊒esn1 opId↪stnf1 esn1✓eVsn1 MONO✓opId". iSplit; [done|].
    rewrite -omo_write_op_length. destruct (length omos1) eqn:Hlen; [done|]. rewrite -Hlen. clear Hlen n.
    rewrite last_lookup -omo_write_op_length in LASTesf1.
    replace (Init.Nat.pred (length omos1)) with (length omos1 - 1) in LASTesf1 by lia.
    iDestruct (big_sepL_lookup with "AllStrongs1") as (ef1 stf1' eVsf1')
      "(ef1↦esf1 & _ & ef1↪stf1' & esf1✓eVsf1' & _ & %eVsf1'EV & _)"; [exact LASTesf1|].
    iDestruct (OmoEinfo_agree with "esf1✓eVsf1 esf1✓eVsf1'") as %<-.
    rewrite eVsf1EV /= in eVsf1'EV. inversion eVsf1'EV.
    have EQsz : size stf1.1.1.1 = size stf1'.1.1.1 by lia. clear H0.

    iDestruct (OmoAuth_OmoCW_l with "M●1 ef1↦esf1") as %[eVf1 HeVf1].
    iDestruct (OmoEinfo_get with "M●1") as "#ef1✓eVf1"; [exact HeVf1|].
    iAssert (⌜ opId ≠ ef1 ⌝)%I with "[-]" as %NEQef1.
    { iIntros "%EQef1". subst ef1. iDestruct (OmoCW_agree_1 with "opId↦esn1 ef1↦esf1") as %[_ <-].
      rewrite -lookup_omo_wr_event in LASTesf1. eapply lookup_omo_event_valid in LASTesf1; [|done].
      rewrite lookup_lt_is_Some in LASTesf1. lia. }
    iDestruct (OmoLt_get_append_w with "M●1 ef1✓eVf1") as "#ef1<opId"; [done|].

    iExists omos1,ef1,esf1,eVop,eVsf1,stf1'. iFrame "Ms◯1 ef1↦esf1 opId✓eVop esf1✓eVsf1 ef1↪stf1' ef1<opId".
    iPureIntro. split_and!; try done; [by rewrite eVsf1EV EQsz|by rewrite -EQsz EQstf1 size_singleton|].
    right. rewrite -EQsz EQstf1 size_singleton. split; [lia|]. exists e,true. done. }

  iDestruct (AllEvents_after_strong_write_event with "AllEvents1 M●1 opId↦esn1 opId⊒esn1 MONO✓opId") as "#AllEvents1'"; [by destruct omos1|done|].

  (* Collect P1 into full ownership *)
  have LeVp1ainfo : Vp1 ⊑ ainfo.1.1.1.2 by apply (LEsarc1 e); rewrite EQsarc1 lookup_singleton.
  iAssert (@{V1} P1 1%Qp)%I with "[P1@Vp1 P1@Vsf1 P1@V0'']" as "P1@V1".
  { iDestruct (view_at_mono_2 _ V1 with "P1@Vp1") as "P1@V1".
    { clear -LeVp1ainfo LeV0'V0'' LeV0''V1. solve_lat. }
    iDestruct (view_at_mono_2 _ V1 with "P1@Vsf1") as "P1@V1'"; [solve_lat|].
    iDestruct (view_at_mono_2 _ V1 with "P1@V0''") as "P1@V1''"; [done|].
    iCombine "P1@V1 P1@V1' P1@V1''" as "P1". rewrite Qp.add_assoc -EQqsa1 Qp.add_comm Hqsa1. done. }

  iCombine "Hγb Hγb1" as "Hγb1".
  replace (ainfo.1.1.1.1/2 + (qsa1/2 + qwa1/2))%Qp with (1/2 + qwa1/2)%Qp; [|by rewrite -Hqsa1 Qp.div_add_distr Qp.add_assoc].

  iMod ("Commit" $! true V1 _ _ _ M1 with "[$⊒V1 $M●1' $P1@V1 $WCOMMIT]") as "HΦ".
  { subst M1. iFrame "⊒M1'@V1". iPureIntro. split_and!; try done; [set_solver-|]. by eexists. }

  iMod ("Hclose" with "[-HΦ l'↦ e0↪ainfo1 Hγb' Hγul M⊢Mw' M⊢Ms' Hγd1 Hγl1]") as "_".
  { repeat iExists _. iFrame "HN M●1 Ms●1 Mw●1 Hγsa1 Hγwa1 Hγb1 Hγm1". rewrite omo_append_w_write_op.
    do 4 iExists _. iExists stnf1,(length Es1),ewf1,eVsn1,eVwf1. iExists 0,zwf1,Vm1,Vwf1,Vp1,(1/2)%Qp,(1/2)%Qp.
    iExists qu1,(1/2)%Qp,upds1,dgds1',lcks1',ulcks1.
    apply (dom_same _ _ _ ainfo1) in Hwarc1e0 as EQdomwarc1. rewrite -EQdomwarc1 lookup_insert Qp.half_half.
    iFrame "AllEvents1' AllWeaks1 omos↦1 omow↦1 Hγu1 Hγd1' Hγl1' Hγul1 esn1✓eVsn1 ewf1✓eVwf1 ⊒stf1w@Vwf1 ⊒stf1s@Vsf1
      ⊒upds1@Vwf1 ⊒ulcks1@Vwf1". destruct ty1; last first.
    { (* Weak counter cannot be in locked state *)
      iDestruct "Hty1" as %(_ & _ & (e' & ainfo' & _ & He' & EQSW) & _).
      rewrite EQsarc1 lookup_singleton_Some in He'. destruct He' as [<- <-]. rewrite Hainfo2 in EQSW. done. }
    iDestruct "Hty1" as "[_ Hty1]". iFrame "Hty1". iSplitL; last iSplitL; last iSplitL.
    - iApply big_sepL_snoc. iFrame "AllStrongs1 NewStrongInner".
    - iApply big_sepL_forall. iIntros "%i %ew %Hew".
      iDestruct (big_sepL_lookup with "AllLocks1") as (eVw z) "[ew↦eVw [%eVwEV %COND]]"; [exact Hew|].
      iExists eVw,z. iFrame "ew↦eVw". iPureIntro. split; [done|]. intros.
      apply COND in H. destruct H as [H|H]; left; [set_solver +H|].
      destruct H as (e' & ainfo' & He' & ewIN).
      rewrite EQsarc1 lookup_singleton_Some in He'. destruct He' as [<- <-].
      set_solver +ewIN SubainfoMw.
    - iRight. iRight. done.
    - iPureIntro. eapply (warc_update_snoc_1 _ _ _ ainfo1 _ _ eVop sarc1 sarc1') in Hwarc1e0 as H; try done; last first.
      { subst eVop. rewrite /= dom_delete_L. set_solver-. } { by apply delete_subseteq. } { subst ainfo1. solve_lat. } { subst ainfo1. done. }
      subst sarc1'. rewrite last_snoc EQsarc1' eVsn1EV.
      have LeainfoV1 : ainfo.1.1.1.2 ⊑ V1 by clear -LeV0'V0'' LeV0''V1; solve_lat.
      eapply (warc_update_2 _ _ _ ainfo1 V1) in Hwarc1e0 as H0; try done; [|subst ainfo1;solve_lat].
      clear eVEV. des. split_and!; try done.
      + by rewrite -EQdomwarc1 in H4.
      + by rewrite EQsarc1 delete_singleton -EQdomwarc1 in H5.
      + rewrite omo_append_w_write_op lookup_app_l; [done|]. apply lookup_lt_Some in HInitWrite1. done.
      + by rewrite last_snoc.
      + by rewrite /ArcAlive Forall_app Forall_singleton.
      + apply EventIdValid_update; [done|]. simpl. apply VALM in eM. rewrite lookup_lt_is_Some in eM. done.
      + rewrite H0 map_fold_empty. replace ((Vbs1 ⊔ V1) ⊔ Vbw1) with ((Vbs1 ⊔ Vbw1) ⊔ V1) by solve_lat.
        rewrite EQsarc1 map_fold_singleton_view_join_total {1}/view_join_total in LeVbs1Vbw1.
        clear -LeVbs1Vbw1 LeVm1V1 LeVs1Vm1 LeainfoV1. solve_lat.
      + solve_lat.
      + unfold SeenUpgrade. intros. destruct (decide (e0 = length E1)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H9. inversion H9. subst eV0. done.
        * rewrite lookup_app_1_ne in H9; [|done]. apply SeenUpgrade1 in H9. destruct (eV0.(type)); try done.
          destruct H9 as [H9|H9]; [by left|]. right. destruct H9 as (e' & ainfo' & He' & e'IN).
          destruct (decide (e' = 0)) as [->|NEQ'].
          -- rewrite Hwarc1e0 in He'. inversion He'. subst ainfo'.
             exists 0,ainfo1. rewrite lookup_insert. split; [done|]. set_solver.
          -- exists e',ainfo'. rewrite lookup_insert_ne; [|done]. rewrite lookup_delete_ne; [|done]. done.
      + unfold SeenDowngrade. intros. destruct (decide (e0 = length E1)) as [->|NEQ].
        * rewrite lookup_app_1_eq in H9. inversion H9. subst eV0. done.
        * rewrite lookup_app_1_ne in H9; [|done]. apply SeenDowngrade1 in H9. destruct (eV0.(type)); try done.
          destruct H9 as [H9|H9]; left; [by set_solver +H9|]. destruct H9 as (e' & ainfo' & He' & e'IN).
          rewrite EQsarc1 lookup_singleton_Some in He'. destruct He' as [<- <-]. set_solver +e'IN SubainfoM.
      + unfold SeenUnlock. intros. apply SeenUnlock1 in H9. destruct H9 as [e0IN|(e' & ainfo' & He' & e0IN)]; left; [set_solver +e0IN|].
        rewrite EQsarc1 lookup_singleton_Some in He'. destruct He' as [<- <-]. set_solver +SubainfoMw e0IN.
      + rewrite /StlistValid Forall_app Forall_singleton. split; [done|]. subst stnf1. done.
      + rewrite H0 /=. solve_lat. }

  iModIntro. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (!ᵃᶜ _)%E.
  iApply wp_hist_inv; [done|]. iIntros "#HInv".

  (* Inv access 2 *)
  iInv "AInv" as "H" "Hclose".
  iDestruct "H" as (?? γs2 ???????) "(%&%&%& %sarc2 & %warc2 & %qsa2 & %qwa2 & %alive2 & %E2 & %Es2 & %Ew2 & %omo2 & %omos2 &
    %omow2 & %stlist2 & %mos2 & %mow2 & %Mono2 & >HN' & >M●2 & >Ms●2 & >Mw●2 & >Hγsa2 & >Hγwa2 & >Hγb2 & >Hγm2 & Alive2)".
  gname_agree with "HN HN'". iClear "HN'".
  iDestruct (ghost_var_agree with "Hγb' Hγb2") as %<-.

  iDestruct "Alive2" as (Vbs2 Vbw2 ty2 uf2 stf2 esf2 ewf2 eVsf2 eVwf2 nsf2) "(%zwf2 & %Vsf2 & %Vwf2 & %Vp2 & %qsa2a & %qsa2b & %qu2 & %qd2 & %upds2 &
    %dgds2 & %lcks2 & %ulcks2 & >#AllEvents2 & >#AllStrongs2 & >#AllWeaks2 & >omos↦2 & >omow↦2 & >Hγu2 & >Hγd2 & >Hγl2 & >Hγul2 &
    >#AllLocks2 & [>#⊒upds2@Vwf2 >#⊒ulcks2@Vwf2] & >#esf2✓eVsf2 & >#ewf2✓eVwf2 & Hnsf2 & P2 & Hty2 & >#⊒stf2s@Vsf2 & >#⊒stf2w@Vwf2 & >Pures)".
  iDestruct "Pures" as %(Subuf2 & LASTesf2 & LASTewf2 & eVsf2EV & eVwf2EV & Hqsa2 & Hqwa2 & VALsarc2 & VALwarc2 & VALsarcwarc2 & SeenClone2 &
    SeenWeakClone2 & HInitWrite2 & LASTstf2 & DOMsarc2 & DOMwarc2 & EQqsa2 & Alive2 & VALeid2 & LeVbs2Vbw2 & GeVsf2 & GeVwf2 &
    SeenUpgrade2 & SeenDowngrade2 & SeenUnlock2 & LEsarc2 & LEwarc2 & VALstlist2 & LeVsf2 & EQnsf2).

  iDestruct (view_at_mono_2 _ V1 with "⊒lcks1@Vsf1") as "⊒lcks1@V1"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V1 ⊒dgds1@V1") as "⊒dgds1".
  iDestruct (view_at_elim with "⊒V1 ⊒lcks1@V1") as "⊒lcks1".
  iDestruct (OmoEview_union_obj with "⊒M@V1 ⊒dgds1@V1") as "⊒M1''@V1".
  iDestruct (view_at_elim with "⊒V1 ⊒M1''@V1") as "⊒M1'".
  iDestruct (OmoEview_union with "⊒Mw ⊒lcks1") as "⊒lcks1'".
  iDestruct (OmoEview_update with "M●2 ⊒M1' ⊒lcks1'") as (Mw1'') "(M●2 & #⊒Mw1'' & M1'⊢Mw1'' & %Sublcks1'Mw1'')".

  wp_apply (append_only_loc_acquire_read with "[$Mw●2 $⊒Mw1'' $omow↦2 $⊒V1]"); [solve_ndisj|].
  iIntros (ew2 genw2 vw2 Vw2 V2 eVw2 eVwn2) "(Pures & Mw●2 & _ & #MAXew2 & #ew2✓eVw2 & #ewn2✓eVwn2 & _ & #⊒V2 & #⊒Mw2@V2 & omow↦2)".
  iDestruct "Pures" as %(Hgenw2 & eVw2EV & LeV1Vw2V2 & eVwn2EV & eVwn2SYNC).
  iDestruct (big_sepL_lookup with "AllWeaks2") as (eVw2' zw2) "(ew2✓eVw2' & [%eVw2'EV %GEzw2] & Hgenw2)"; [exact Hgenw2|].
  iDestruct (OmoEinfo_agree with "ew2✓eVw2 ew2✓eVw2'") as %<-. rewrite eVw2EV /= in eVw2'EV. subst vw2.
  iDestruct (ghost_map_lookup with "Hγwa2 e0↪ainfo1") as %Hwarc2e0.

  (* Prove that no other strong arcs exist *)
  destruct nsf2; last first.
  { iDestruct "Hnsf2" as "(_ & _ & _ & e0↪ainfo' & _)". by iDestruct (ghost_map_elem_valid_2 with "e0↪ainfo1 e0↪ainfo'") as %[? _]. }

  destruct (decide (zw2 = 1%Z)) as [->|NEQzw2]; last first.
  { (* Read non-`1` value. Other weak arcs might exist *)
    set ainfo2 := (ainfo1.1.1.1.1, ainfo1.1.1.1.2 ⊔ V2, ainfo1.1.1.2, ainfo1.1.2, cas_only).
    set warc2' := <[0:=ainfo2]> (delete 0 warc2).
    iMod (ghost_map_delete with "Hγwa2 e0↪ainfo1") as "Hγwa2".
    iMod (ghost_map_insert 0 ainfo2 with "Hγwa2") as "[Hγwa2 e0↪ainfo2]"; [by apply lookup_delete|].

    iDestruct (ghost_var_agree with "Hγl1 Hγl2") as %<-.
    iDestruct (ghost_var_agree with "Hγul Hγul2") as %<-.
    iDestruct (ghost_var_agree with "Hγd1 Hγd2") as %<-.
    iDestruct "Hγd2" as "[Hγd2 Hγd]". iDestruct "Hγl2" as "[Hγl2 _]".

    iMod ("Hclose" with "[-HΦ l'↦ Hγb' Hγul e0↪ainfo2 Hγd]") as "_".
    { repeat iExists _. iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγb2 Hγm2". rewrite omo_insert_r_write_op.
      iNext. do 9 iExists _. iExists 0,_,Vsf2. repeat iExists _. eapply (dom_same _ _ _ ainfo2) in Hwarc2e0 as EQdom. rewrite -EQdom.
      iFrame "AllEvents2 AllStrongs2 AllWeaks2 omos↦2 omow↦2 Hγu2 Hγd2 Hγl2 Hγul2 AllLocks2 ⊒upds2@Vwf2 ⊒ulcks2@Vwf2
        esf2✓eVsf2 ewf2✓eVwf2 Hty2 ⊒stf2s@Vsf2 ⊒stf2w@Vwf2".
      rewrite Hwarc2e0 lookup_insert. iPureIntro. eapply (warc_update_1 _ _ _ ainfo2) in Hwarc2e0 as H; try done; [|solve_lat].
      eapply (warc_update_2 _ _ _ ainfo2) in Hwarc2e0 as H0; try done. clear eVEV. des. split_and!; try done.
      - rewrite H0. replace (Vbs2 ⊔ (Vbw2 ⊔ V2)) with ((Vbs2 ⊔ Vbw2) ⊔ V2) by solve_lat. clear -LeVbs2Vbw2. solve_lat.
      - rewrite H0. simpl in *. solve_lat. }

    have Subulcks1lcks1' : ulcks1 ⊆ lcks1'.
    { symmetry in EQnsf2. apply size_empty_inv in EQnsf2. fold_leibniz. rewrite EQnsf2 dom_empty_iff_L in DOMsarc2. rewrite DOMsarc2 in SeenUnlock2.
      unfold subseteq, set_subseteq_instance. intros. apply SeenUnlock2 in H. destruct H as [H|H]; [done|]. destruct H as (e' & ainfo' & He' & _). done. }

    iModIntro. wp_pures. rewrite bool_decide_false; [|lia].
    iDestruct "l'↦" as (?) "l'↦". iDestruct "He0" as (eV0) "[e0✓eV0 %eV0EV]".
    wp_write. iApply "HΦ". iExists 1. iFrame "l'↦". iExists V2. iFrame "⊒V2". iSplit.
    - do 14 iExists _. iExists opId,eV0,eVop. repeat iExists _. subst M1. iFrame "HN AInv ⊒M1'@V1 e0↪ainfo2 ⊒Ms@V0'' e0✓eV0 opId✓eVop Hγd".
      iDestruct (view_at_mono_2 _ V1 with "⊒Mw@V0''") as "⊒Mw@V1"; [solve_lat|].
      iDestruct (OmoEview_union_obj with "⊒Mw@V1 ⊒lcks1@V1") as "⊒Mw'@V1". iFrame "⊒Mw'@V1".
      subst ainfo2 ainfo1. simpl. iFrame "Hγb' Hγul". iSplit.
      + iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. clear -LeV0'V0'' LeV0''V1 LeV1Vw2V2. solve_lat.
      + iPureIntro. split_and!; try done; [set_solver-|by exists e|set_solver-|set_solver +Subulcks1lcks1'].
    - iPureIntro. split; [done|]. solve_lat. }

  (* Read `1` from weak counter. No other weak arcs exist *)
  (* Prove that the message that we read is the last one *)
  destruct (decide (genw2 = length omow2 - 1)) as [->|NEQ]; last first.
  { (* Suppose next message exists *)
    have [ew2' Hew2'] : is_Some (omo_write_op omow2 !! (S genw2)).
    { rewrite lookup_lt_is_Some -omo_write_op_length. apply lookup_lt_Some in Hgenw2. rewrite -omo_write_op_length in Hgenw2. lia. }
    iDestruct (big_sepL_lookup with "AllWeaks2") as (eVw2' zw2') "(ew2'✓eVw2' & [%eVw2'EV %GZvw2'] & Hgenw2')"; [exact Hew2'|].
    iDestruct "Hgenw2'" as (omow2' ew2'' eVw2'' zw2'') "(Mw◯2 & ew2''✓eVw2'' & [%Hew2 %eVw2''EV] & CASE)".
    iDestruct (OmoAuth_OmoSnapOmo with "Mw●2 Mw◯2") as %PREFIXomow2.
    replace (S genw2 - 1) with genw2 in Hew2 by lia.
    rewrite -lookup_omo_wr_event in Hew2.
    eapply omo_prefix_lookup_Some in Hew2; [|exact PREFIXomow2].
    rewrite lookup_omo_wr_event omo_insert_r_write_op Hgenw2 in Hew2. inversion Hew2. subst ew2''.
    iDestruct (OmoEinfo_agree with "ew2✓eVw2 ew2''✓eVw2''") as %<-.
    rewrite eVw2EV /= in eVw2''EV. inversion eVw2''EV. subst zw2''.

    iDestruct (ghost_var_agree with "Hγd1 Hγd2") as %<-.
    iDestruct (ghost_var_agree with "Hγl1 Hγl2") as %<-.
    symmetry in EQnsf2. apply size_empty_inv in EQnsf2. fold_leibniz.
    rewrite EQnsf2 dom_empty_iff_L in DOMsarc2. subst sarc2.

    iDestruct "CASE" as "[(%e2' & %eV2' & e2'↦ew2' & e2'✓eV2' & e2'⊒ew2' & (_ & -> & %CASE))|[[_ ->]|[[_ ->]|[% _]]]]"; [..|done].
    - (* 1 -> 2 *) iDestruct (OmoAuth_OmoEinfo with "M●2 e2'✓eV2'") as %HeV2'.
      iAssert (⌜ e2' ∈ dgds1' ⌝)%I with "[-]" as %e2'IN.
      { destruct CASE as [eV2'EV|(e' & eV2'EV & He')].
        - apply SeenDowngrade2 in HeV2'. rewrite eV2'EV in HeV2'. by destruct HeV2' as [e2'IN|(e' & ainfo' & He' & _)].
        - have EQ : e' = 0 by apply He'; apply elem_of_dom_2 in Hwarc2e0. subst e'.
          specialize (SeenWeakClone2 _ _ _ _ Hwarc2e0 HeV2' eV2'EV).
          iPureIntro. clear -SubainfoM SeenWeakClone2 Hainfo1. set_solver. }
      iDestruct (OmoHb_HbIncluded with "e2'⊒ew2' M1'⊢Mw1''") as %ew2'Mw1''; [set_solver +e2'IN|].
      iDestruct (big_sepS_elem_of with "MAXew2") as "ew2'≤ew2"; [exact ew2'Mw1''|].
      iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event (S genw2)) (wr_event genw2) with "Mw●2 ew2'≤ew2") as %LE;
      try (by rewrite lookup_omo_wr_event omo_insert_r_write_op). simpl in LE. lia.
    - (* 1 -> 0 *) destruct (decide (S genw2 = length omow2 - 1)) as [EQ|NEQ']; last first.
      { have [ew2'' Hew2''] : is_Some (omo_write_op omow2 !! (S (S genw2))).
        { rewrite lookup_lt_is_Some -omo_write_op_length. apply lookup_lt_Some in Hew2'. rewrite -omo_write_op_length in Hew2'. lia. }
        iClear "ew2''✓eVw2''". clear eVw2''EV.
        iDestruct (big_sepL_lookup with "AllWeaks2") as (eVw2'' zw2'') "(ew2''✓eVw2'' & [%eVw2''EV %GZvw2''] & Hgenw2'')"; [exact Hew2''|].
        iDestruct "Hgenw2''" as (omow2'' ew2''' eVw2''' zw2''') "(Mw◯2' & ew2'''✓eVw2''' & [%Hew2''' %eVw2'''EV] & CASE)".
        iDestruct (OmoAuth_OmoSnapOmo with "Mw●2 Mw◯2'") as %PREFIXomow2'.
        replace (S (S genw2) - 1) with (S genw2) in Hew2''' by lia. rewrite -lookup_omo_wr_event in Hew2'''.
        eapply omo_prefix_lookup_Some in Hew2'''; [|exact PREFIXomow2'].
        rewrite lookup_omo_wr_event omo_insert_r_write_op Hew2' in Hew2'''. inversion Hew2'''. subst ew2'''.
        iDestruct (OmoEinfo_agree with "ew2'✓eVw2' ew2'''✓eVw2'''") as %<-.
        rewrite eVw2'EV /= in eVw2'''EV. inversion eVw2'''EV. subst zw2'''.
        iDestruct "CASE" as "[(%&%& _ & _ & _ & [% _])|[[% _]|[[% _]|[% _]]]]"; try lia. }

      rewrite EQ omo_write_op_length in Hew2'.
      replace (length (omo_write_op omow2) - 1) with (Init.Nat.pred (length (omo_write_op omow2))) in Hew2' by lia.
      rewrite -last_lookup LASTewf2 in Hew2'. inversion Hew2'. subst ew2'.
      iDestruct (OmoEinfo_agree with "ewf2✓eVwf2 ew2'✓eVw2'") as %<-.
      rewrite eVwf2EV /= in eVw2'EV. inversion eVw2'EV. subst zwf2. replace (1 - 1)%Z with 0%Z by lia.
      destruct ty2; [|by iDestruct "Hty2" as %[? _]; lia].
      iDestruct "Hty2" as "[_ [%SZstf2 _]]". symmetry in SZstf2.
      have SZstf2' : size stf2.2.1.1 = 0 by lia. apply size_empty_inv in SZstf2'. fold_leibniz.
      apply elem_of_dom_2 in Hwarc2e0. rewrite DOMwarc2 SZstf2' in Hwarc2e0. done.
    - (* 1 -> -1 *) iDestruct (big_sepL_lookup with "AllLocks2") as (eVw2'' zw2') "[ew2'✓eVw2'' [%eVw2''EV' %COND]]"; [exact Hew2'|].
      iDestruct (OmoEinfo_agree with "ew2'✓eVw2' ew2'✓eVw2''") as %<-.
      rewrite eVw2'EV in eVw2''EV'. inversion eVw2''EV'. subst zw2'.
      have COND' : (-1)%Z = (-1)%Z by lia. apply COND in COND' as [ew2'IN|(e' & ainfo' & He' & _)]; [|done].
      iDestruct (big_sepS_elem_of _ _ ew2' with "MAXew2") as "ew2'≤ew2"; [set_solver +Sublcks1'Mw1'' ew2'IN|].
      iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event (S genw2)) (wr_event genw2) with "Mw●2 ew2'≤ew2") as %LE;
      try (by rewrite lookup_omo_wr_event omo_insert_r_write_op). simpl in LE. lia. }

  replace (length omow2 - 1) with (Init.Nat.pred (length omow2)) in Hgenw2 by lia.
  rewrite omo_write_op_length -last_lookup LASTewf2 in Hgenw2. inversion Hgenw2. subst ew2.
  iDestruct (OmoEinfo_agree with "ewf2✓eVwf2 ew2✓eVw2") as %<-.
  rewrite eVwf2EV in eVw2EV. inversion eVw2EV. subst zwf2 Vw2.

  (* Collect all fractions *)
  destruct ty2; [|by iDestruct "Hty2" as %[? _]; lia].
  iDestruct "Hty2" as "[_ [%SZstf2 _]]".
  have SZstf2' : size stf2.2.1.1 = 1 by lia. apply size_1_elem_of in SZstf2' as [x Hstf2]. fold_leibniz.
  rewrite Hstf2 in DOMwarc2. apply elem_of_dom_2 in Hwarc2e0 as e0INdom. rewrite DOMwarc2 elem_of_singleton in e0INdom. subst x.
  apply dom_singleton_inv_L in DOMwarc2 as [x Hwarc2]. rewrite Hwarc2 lookup_singleton in Hwarc2e0. inversion Hwarc2e0. subst x.
  symmetry in EQnsf2. apply size_empty_inv in EQnsf2. fold_leibniz.
  rewrite EQnsf2 dom_empty_iff_L in DOMsarc2.

  rewrite DOMsarc2 map_fold_empty in Hqsa2. subst qsa2. rewrite Hqsa2.
  rewrite Hwarc2 map_fold_singleton_frac_sum /frac_sum in Hqwa2.
  iCombine "Hγb' Hγb2" as "Hγb2".
  have EQfrac : (1/2/2 + (1/2 + qwa2/2))%Qp = 1%Qp; [|rewrite EQfrac].
  { subst ainfo1. simpl in *. rewrite Qp.add_assoc (Qp.add_comm (1/2/2)%Qp (1/2)%Qp) -Qp.add_assoc -Qp.div_add_distr Hqwa2. compute_done. }
  iMod (ghost_var_update false with "Hγb2") as "Hγb2".
  rewrite -{14}EQfrac. iDestruct "Hγb2" as "[Hγb Hγb2]".

  (* Obtain na points-to from append_only_loc *)
  rewrite DOMsarc2 Hwarc2 map_fold_empty map_fold_singleton_view_join_total /view_join_total in LeVbs2Vbw2.
  rewrite Hwarc2 map_fold_singleton_view_join_total /view_join_total /= in LeVsf2.
  have LeVp2ainfo1 : Vp2 ⊑ ainfo1.1.1.1.2 by apply (LEwarc2 0); rewrite Hwarc2 lookup_singleton.
  have Leainfo1V2 : ainfo1.1.1.1.2 ⊑ V2 by subst; clear -LeV0'V0'' LeV0''V1 LeV1Vw2V2; solve_lat.
  have LeVwf2V2 : Vwf2 ⊑ V2 by clear -LeV1Vw2V2; solve_lat.
  have LeVbs2Vbw2' : Vbs2 ⊔ Vbw2 ⊑ V2 by solve_lat.

  iDestruct (view_at_mono_2 _ V2 with "omos↦2") as "omos↦2"; [solve_lat|]. iDestruct (view_at_mono_2 _ V2 with "omow↦2") as "omow↦2"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V2 omos↦2") as "omos↦2". iDestruct (view_at_elim with "⊒V2 omow↦2") as "omow↦2".
  iMod (append_only_loc_to_na with "HInv Ms●2 omos↦2") as (vs es eVs) "(ls↦ & [Ms●2 _] & #es✓eVs & [%Hes %eVsEV])"; [solve_ndisj|].
  iMod (append_only_loc_to_na with "HInv Mw●2 omow↦2") as (vw ew eVw) "(lw↦ & [Mw●2 _] & #ew✓eVw & [%Hew %eVwEV])"; [solve_ndisj|].
  rewrite omo_insert_r_write_op LASTewf2 in Hew. inversion Hew. subst ew.
  iDestruct (OmoEinfo_agree with "ewf2✓eVwf2 ew✓eVw") as %<-.
  rewrite eVwf2EV /= in eVwEV. subst vw.

  iMod ("Hclose" with "[-HΦ l'↦ ls↦ lw↦]") as "_". { repeat iExists _. iFrame "HN M●2 Ms●2 Mw●2 Hγsa2 Hγwa2 Hγm2 Hγb2". }

  iModIntro. wp_pures. wp_write. iDestruct "l'↦" as (?) "l'↦".
  wp_write. wp_pures. iApply "HΦ". iExists 0. by iFrame "l'↦ ls↦ lw↦".
Qed.

End Arc.
