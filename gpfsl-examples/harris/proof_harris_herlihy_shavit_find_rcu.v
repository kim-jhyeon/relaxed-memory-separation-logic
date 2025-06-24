From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.logic Require Import logatom atomics invariants readonly_ptsto.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.harris Require Import code_harris_operations_rcu spec_harris_rcu proof_harris_def_lemma_rcu.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc reachability.
From gpfsl.examples.smr Require Import rcu.traversal_spec.

Local Instance frame_exist_instantiate_disabled :
  FrameInstantiateExistDisabled := {}.

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Section Harris_herlihy_shavit_find.
Context `{!noprolG Σ, !atomicG Σ, !harrisG Σ}.

Local Notation iProp := (iProp Σ).
Local Notation vProp := (vProp Σ).

Implicit Types
  (γg γk γs γks γkn γr γl γls γkg γgl γp γw γa γgn γko γag γni γrdom : gname) (lb ub keyv : Z) (l node : loc)
  (nodes : gset gname) (NI : gmap gname node_info_type) (ninfo : node_info_type) (lrdom : loc)
  (Mag : gmap aid gname) (Mwr : gmap event_id gname) (kM : gmap Z (gname * eView))
  (kN : gmap Z (gname * gname * gname * gname)) (LP : list gname) (LPN : gset gname)
  (E : history harris_event) (El : history loc_event) (eVl : omo_event loc_event)
  (GL : list (gname * per_key_state))
  (OL : list ((Z * (gname * gname * (history harris_event) * omoT * list per_key_state)) * (gname * gname)))
  (NG : gmap loc gname).

Hypothesis (N rcuN : namespace).
Hypothesis (DISJ_N_rcuN : N ## rcuN).
Hypothesis (DISJ_N_histN : N ## histN).
Hypothesis (DISJ_rcuN_histN : rcuN ## histN).
Hypothesis (rcu : rcu_traversal_spec Σ rcuN).

Local Open Scope nat_scope.

Definition HHSLoopInv γr γni γag γk γko γrg γrdom lrdom p M lic keyv : vProp :=
  ∃ np nf np_next,
    HLoopInvInternal rcuN rcu p (length p - 1) γr γni γag γk γko M keyv γrg γrdom lrdom np np_next nf ∗
    lic ↦ #np ∗ (lic >> 1) ↦ #nf.

Lemma harris_herlihy_shavit_find_spec :
  harris_find_spec_weak' N rcuN rcu harris_herlihy_shavit_find.
Proof.
  iIntros (l lc). intros. rename LT1 into LTlb. rename LT2 into LTub. rename V into V0.
  Local Opaque SeenKey.
  iIntros "#⊒V0 #SeenKey #Hγg #keyv↪γ #LInvInnerInit".
  Local Transparent SeenKey.

  iPoseProof "SeenKey" as (??????????????) "(Hγg' & IRD & keyv↪γ' & ⊒M & HInv & Iγh &
    NIγh & %EQlocninfoh & ⊒Mh0 & ⊒ninfoh & %CONDkeyv)".
  iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
  destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & _ & <-). iClear "Hγg'".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".

  iIntros (Φ) "!> (lc↦ & lc₁↦ & G) HΦ".
  iAssert (∃ p, HHSLoopInv γr γni γag γk γko γrg γrdom lrdom p M lc keyv)%I
    with "[lc↦ lc₁↦ ]" as (p) "LInv".
  { iExists [li_init]. repeat iExists _. iFrame "LInvInnerInit". iFrame. }
  iCombine "LInv SeenKey" as "RES".
  Local Opaque SeenKey.
  iDestruct (view_at_intro_incl with "RES ⊒V0") as (V0') "(#⊒V0' & %LeV0V0' & [LInv@V0' #SeenKey@V0'])".
  Local Transparent SeenKey.

  iLöb as "IH" forall (p V0' LeV0V0') "⊒V0' SeenKey@V0'".
  iDestruct "LInv@V0'" as (???) "(#LInvInt@V0' & lc↦ & lc₁↦)".
  iPoseProof "LInvInt@V0'" as "(PATH✓ & T✓ & INITp & INCkey & LTkeyv & H & CONp & BIGp@V0' & #BIG_GBI@V0' & #BIG_marked)".
  iEval (rewrite view_at_objective_iff) in "PATH✓ T✓ INITp INCkey LTkeyv H CONp BIG_marked".
  iDestruct (view_at_elim with "⊒V0' BIG_GBI@V0'") as "BIG_GBI". iClear "BIG_GBI@V0'".
  iDestruct "H" as (?? ninfolip eVlip eVlif tvalip tvalif) "(NIlip & lip✓eVlip & lif✓eVlif &
    (%Hpidx & %LASTp & %EQlocninfolip & %eVlipEV & %eVlifEV))".
  rewrite -last_lookup' LASTp in Hpidx. inversion Hpidx. subst lip. clear Hpidx.
  iRename "NIlip" into "NIlif". rename ninfolip into ninfolif. rename np into npf. rename EQlocninfolip into EQlocninfolif.
  iDestruct (OmoEinfo_agree with "lif✓eVlif lip✓eVlip") as %<-. iClear "lip✓eVlip".
  rewrite eVlifEV in eVlipEV. inversion eVlipEV. subst np_next tvalip. clear eVlipEV.

  iAssert (⌜ ninfoh.(base_view) ⊑ V0' ⌝)%I with "[-]" as %LeninfohV0'.
  { iPoseProof "SeenKey@V0'" as (??????????????) "(Hγg' & _ & _ & _ & _ & Iγh' &
      NIγh' & %EQlocninfoh' & _ & ⊒ninfoh@V0' & _)".
    iEval (rewrite view_at_objective_iff) in "Hγg' Iγh' NIγh'".
    iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
    destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & _ & <-). iClear "Hγg'".
    iDestruct (InitNode_agree with "Iγh Iγh'") as %<-. iClear "Iγh'".
    iDestruct (NodeInfo_agree_1 with "NIγh NIγh'") as %<-. iClear "NIγh'".
    iEval (rewrite view_at_unfold monPred_at_in) in "⊒ninfoh@V0'".
    iDestruct "⊒ninfoh@V0'" as %Le. done. }

  iDestruct (view_at_elim with "⊒V0' lc↦") as "lc↦".
  iDestruct (view_at_elim with "⊒V0' lc₁↦") as "lc₁↦".

  wp_lam. wp_pure _ credit:"£". wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (! _)%E.

  (* Inv access 1: non-atomic read of key value *)
  Local Opaque HarrisInternalInv.
  iInv "HInv" as "H" "Hclose".
  Local Transparent HarrisInternalInv.
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (γkn1 γr1 γp1 γni1 γag1 lb1 ub1 γrdom1 lrdom1 kN1 LP1 LPN1 NI1 Mag1) "(Hγg' & Hγr1 &
    Hγkn1 & Hγp1 & Hγni1 & Hγag1 & HkN1 & Hnodes1 & HLP1 & #SInv1 & SND1 & (%VALdom1 & %VALLP1 & %SubLPN1NG1))".
  iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
  destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".

  iAssert (∃ γnf ninfof,
    NodeInfo γr γni γag γnf ninfof ∗
    ⎡lif.(eid) ↪[ninfolif.(node_γwm)]□ γnf⎤ ∗
    LinkPointsTo γr lif γnf ∗
    ⌜ ninfof.(node_loc) = nf ∧ ninfof.(base_view) ⊑ V0'
    ∧ (ninfolif.(node_key) < ninfof.(node_key))%Z ⌝)%I
    with "[-]" as (??) "(#NIγnf & #lif↪γwm & #lif↦ₗγnf & (%EQlocninfof & %LeninfofV0' & %LTkeyninfolifninfof))".
  { rewrite last_lookup' in LASTp.
    iDestruct (big_sepL_lookup_obj with "BIGp@V0'") as "H"; [done|].
    iDestruct "H" as (?) "(WRlif & EINFO & _ & ⊒eVlif@V0')".
    iEval (rewrite view_at_objective_iff) in "WRlif EINFO".
    iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".

    iDestruct "WRlif" as (??) "(NIlif' & Hγw◯ & %lifIN)".
    iDestruct (NodeInfo_agree_1 with "NIlif NIlif'") as %<-. iClear "NIlif'".
    iDestruct (ReachableInv_NodeInfo with "Hγr1 NIlif") as %lifNI1.
    iDestruct (big_sepS_elem_of with "Hnodes1") as "H"; [exact lifNI1|].
    iDestruct "H" as (n ??????) "(_ & _ & _ & NI & [%EQloc _] & Hγw & _ & #Link & _)".
    iDestruct (NodeInfo_agree_1 with "NIlif NI") as %<-. iClear "NI".

    rewrite elem_of_list_lookup in lifIN. destruct lifIN as [gen Hgen].
    iDestruct (mono_list_idx_own_get gen with "Hγw◯") as "IDX"; [done|].
    iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hgen'.

    destruct (decide (ninfolif.(node_key) ≠ ub)) as [CONDninfolifub|CONDninfolifub]; last first.
    { iDestruct "Link" as (?) "[EINFO [%Hwr %EV]]".
      rewrite Hwr in Hgen'. destruct gen; [|done]. inversion Hgen'.
      iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".
      rewrite EV in eVlifEV. inversion eVlifEV. }

    iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hgen'|].
    iDestruct "H" as (???? γnf ninfof) "(EINFO & _ & [%EV _] & _ & lif↪γwm & NIγnf &
      %EQlocninfof & _ & lif↦ₗγnf & [%Le %LTkey] & _)".
    iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".
    rewrite EV in eVlifEV. inversion eVlifEV. subst node' tval. clear eVlifEV.
    iEval (rewrite EV /= view_at_unfold monPred_at_in) in "⊒eVlif@V0'".
    iDestruct "⊒eVlif@V0'" as %LeVmV0'.
    repeat iExists _. iFrame "NIγnf lif↪γwm". iSplitR; [destruct lif; iFrame "lif↦ₗγnf"|].
    iPureIntro. split_and!; try done. solve_lat. }

  iDestruct (ReachableInv_NodeInfo with "Hγr1 NIγnf") as %γnfNI1.
  iDestruct (big_sepS_delete with "Hnodes1") as "[H Hnodes1]"; [exact γnfNI1|].
  iDestruct "H" as (? γls1 El1 omol1 mol1 ninfo1 Mwr1) "(Ml1● & HMwr1 & %VALdomMwr1 & #NIγnf' &
    [%EQlocninfof' %CONDkeyninfof] & Hγw1 & #RESl1@ninfof & #Linkl1 & Lastl1)".
  iDestruct (NodeInfo_agree_1 with "NIγnf NIγnf'") as %<-. iClear "NIγnf'".
  rewrite EQlocninfof in EQlocninfof'. subst node.

  iPoseProof "RESl1@ninfof" as "(NINITγnf@ninfof & ⊒Mnf0@ninfof & ⊒γnf_ro@ninfof & ⊒γnf_dom@ninfof & BIγnf@ninfof)".
  iDestruct (view_at_mono_2 _ V0' with "BIγnf@ninfof") as "BIγnf@V0'"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V0' BIγnf@V0'") as "BIγnf". iClear "BIγnf@ninfof BIγnf@V0'".
  iDestruct (view_at_mono_2 _ V0' with "⊒Mnf0@ninfof") as "⊒Mnf0@V0'"; [solve_lat|].
  iDestruct (big_sepL_lookup with "BIG_GBI") as "H"; [rewrite last_lookup' in LASTp;exact LASTp|].
  iDestruct "H" as (?) "(NIlif' & BIlif & GBIlif & (%&%& lif↪γwm' & NIγnf' & _ & GBIγnf))".
  iDestruct (NodeInfo_agree_1 with "NIlif NIlif'") as %<-. iClear "NIlif'".
  iDestruct (ghost_map_elem_agree with "lif↪γwm lif↪γwm'") as %<-. iClear "lif↪γwm'".
  iDestruct (NodeInfo_agree_1 with "NIγnf NIγnf'") as %<-. iClear "NIγnf'".
  iDestruct (view_at_mono_2 _ V0' with "⊒γnf_ro@ninfof") as "⊒γnf_ro@V0'"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V0' ⊒γnf_ro@V0'") as "⊒γnf_ro".

  iMod (rcu.(Guard_acc) with "GBIγnf G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V0'') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V0'") as (V0''') "(#⊒V0''' & %LeV0'V0''' & RES)".
  iEval (rewrite view_at_later) in "RES".
  iDestruct "RES" as (??) "(>NI & >%EQaid & #HistInv & >omol1↦ & >γnf_ro↦ & >γnf_dom↦)".
  iEval (rewrite view_at_objective_iff) in "NI HistInv".
  iDestruct (NodeInfo_agree_2 with "NIγnf NI") as %[<- <-]; [done|]. clear EQaid. iClear "NI".
  rewrite EQlocninfof.

  wp_apply (ROSeen_read_non_atomic with "[$⊒γnf_ro $γnf_ro↦ $⊒V0''']"); [solve_ndisj|].
  iIntros (V1) "([_ %LeV0'''V1] & #⊒V1 & γnf_ro↦)".
  iMod ("RESreturn" with "[omol1↦ γnf_ro↦ γnf_dom↦]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omol1↦ γnf_ro↦ γnf_dom↦] ⊒V1").
    have ? : V0'' ⊔ V0''' ⊑ V1 ⊔ V0'' by solve_lat.
    have ? : (V0'' ⊔ V0''') ⊔ V1 = V1 ⊔ V0'' by solve_lat.
    repeat iExists _. iFrame "NIγnf HistInv omol1↦ γnf_ro↦ γnf_dom↦". done. }
  iModIntro.

  (* Close the invariant *)
  iDestruct (big_sepS_delete_2 with "[Ml1● Hγw1 HMwr1 Lastl1] Hnodes1") as "Hnodes1".
  { repeat iExists _. iFrame "Ml1● NIγnf HMwr1 RESl1@ninfof Hγw1 Linkl1 Lastl1". done. }

  iMod ("Hclose" with "[Hγr1 Hγkn1 Hγp1 Hγni1 Hγag1 HLP1 HkN1 Hnodes1 SND1]") as "_".
  { repeat iExists _. iFrame "Hγg Hγr1 Hγkn1 Hγp1 Hγni1 Hγag1 HLP1 HkN1 Hnodes1 SInv1 SND1".
    iPureIntro. done. }

  iModIntro. wp_pures.
  have [LTninfofkeyv|LEkeyvninfof] : (ninfof.(node_key) < keyv ∨ keyv ≤ ninfof.(node_key))%Z by lia.
  { (* Current node has smaller key value. Proceed to next iteration *)
    rewrite bool_decide_true; [|lia].
    wp_pures. rewrite !shift_0. wp_write.
    wp_pure _ credit:"£". wp_pures. rewrite shift_0 -[Z.to_nat 1]/(1%nat). wp_bind (!ᵃᶜ_)%E.

    (* Inv access 2 *)
    Local Opaque HarrisInternalInv.
    iInv "HInv" as "H" "Hclose".
    Local Transparent HarrisInternalInv.
    iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
    iDestruct "H" as (γkn2 γr2 γp2 γni2 γag2 lb2 ub2 γrdom2 lrdom2 kN2 LP2 LPN2 NI2 Mag2) "(Hγg' & Hγr2 &
      Hγkn2 & Hγp2 & Hγni2 & Hγag2 & HkN2 & Hnodes2 & HLP2 & #SInv2 & SND2 & (%VALdom2 & %VALLP2 & %SubLPN2NG2))".
    iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
    destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".

    iDestruct (ReachableInv_NodeInfo with "Hγr2 NIγnf") as %γnfNI2.
    iDestruct (big_sepS_delete with "Hnodes2") as "[H Hnodes2]"; [exact γnfNI2|].
    iDestruct "H" as (? γls2 El2 omol2 mol2 ninfo2 Mwr2) "(Ml2● & HMwr2 & %VALdomMwr2 & #NIγnf' &
      [%EQlocninfof' _] & Hγw2 & #RESl2@ninfof & #Linkl2 & Lastl2)".
    iDestruct (NodeInfo_agree_1 with "NIγnf NIγnf'") as %<-. iClear "NIγnf'".
    rewrite EQlocninfof in EQlocninfof'. subst node.

    (* Collect observation from Guard *)
    iAssert (|={_}=> rcu.(Guard) γrdom γrg g rlV ∗
      ∃ Mnf0, SeenEdges γnf Mnf0 ∗
        if decide (rlV !! ninfof.(node_aid) = None)
        then emp
        else ∃ n e,
          ⎡mono_list_idx_own ninfof.(node_γw) n e⎤ ∗
          ⌜ rlV !! ninfof.(node_aid) = Some n ∧ e ∈ Mnf0 ⌝)%I
      with "[G]" as ">[G (%& #⊒Mnf0 & #COND_Mnf0)]".
    { iDestruct (view_at_elim with "⊒V0' ⊒Mnf0@V0'") as "⊒Mnf0".
      destruct (rlV !! ninfof.(node_aid)) as [n|] eqn:HrlV; last first.
      { iModIntro. iFrame "G". iExists _. iFrame "⊒Mnf0". }

      iDestruct (view_at_intro with "BIγnf") as (Vb) "[_ BIγnf']".
      iMod (rcu.(Guard_seen_linked) with "G BIγnf'") as "[G #>H]"; [solve_ndisj|done|].
      iClear "BIγnf'". clear Vb.
      iDestruct "H" as (???) "(NI & %EQaid & IDX & ⊒e)".
      iDestruct (NodeInfo_agree_2 with "NIγnf NI") as %[<- <-]; [done|].
      clear EQaid. iClear "NI".
      iDestruct (SeenEdges_union with "⊒Mnf0 ⊒e") as "⊒Mnf".

      iModIntro. iFrame "G". iExists _. iFrame "⊒Mnf". simpl.
      repeat iExists _. iFrame "IDX". iPureIntro. split; [done|]. set_solver-. }

    (* Apply `traverse_step_pre` on the head location before acquire read *)
    have keyvkN2 : keyv ∈ dom kN2 by apply VALdom2.
    rewrite elem_of_dom in keyvkN2. destruct keyvkN2 as [x kN2keyv].
    iDestruct (big_sepM_lookup_acc with "HkN2") as "[H HkN2]"; [exact kN2keyv|].
    iDestruct "H" as (???? E2 omo2 ES2 GL2) "(-> & #keyv↪γ' & Mkeyv● & OEI2 & %COND_ES2 & H)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
    inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".

    iDestruct (OmoAuth_OmoEview with "Mkeyv● ⊒M") as %VAL_M_E2.
    iDestruct (traverse_step_pre with "OEI2 ⊒M ⊒Mnf0") as (Mnf) "(%SubMnf0Mnf & #⊒Mnf & #M⊢Mnf)".
    { rewrite elem_of_subseteq. intros e eM.
      apply VAL_M_E2 in eM as E2e. rewrite -COND_ES2 in E2e. done. }
    iDestruct ("HkN2" with "[Mkeyv● OEI2 H]") as "HkN2".
    { repeat iExists _. iFrame "Mkeyv● keyv↪γ OEI2 H". iPureIntro. split_and!; try done. }

    iMod (rcu.(Guard_acc) with "GBIγnf G") as "H"; [solve_ndisj|].
    iDestruct "H" as (V1') "[RES RESreturn]".
    iDestruct (view_join_elim' with "RES ⊒V1") as (V1'') "(#⊒V1'' & %LeV1V1'' & RES)".
    iEval (rewrite view_at_later) in "RES".
    iDestruct "RES" as (??) "(>NI & >%EQaid & _ & >omol2↦ & >γnf_ro↦ & >γnf_dom↦)".
    iEval (rewrite view_at_objective_iff) in "NI".
    iDestruct (NodeInfo_agree_2 with "NIγnf NI") as %[<- <-]; [done|]. clear EQaid. iClear "NI".

    iDestruct "⊒Mnf" as (iMnf) "[⊒iMnf COND_iMnf]".
    wp_apply (append_only_loc_acquire_read with "[$Ml2● $omol2↦ $⊒iMnf $⊒V1'']"); [solve_ndisj|].
    iIntros (el2 genl2 vl2 Vl2 V2 eVl2 eVln2)
      "(Pures & Ml2● & _ & #UBl2 & #el2✓eVl2 & #eln2✓eVln2 & #el2=eln2 & #⊒V2 & #⊒iMnf'@V2 & omol2↦)".
    iDestruct "Pures" as %(Eqgenl2 & eVl2EV & LeV1''Vl2V2 & eVln2EV & eVln2SYNC).
    iDestruct (SeenEdges_post_get with "UBl2 ⊒iMnf'@V2 eln2✓eVln2 COND_iMnf") as "[UBl2' ⊒Mnf'@V2]".

    iMod ("RESreturn" with "[omol2↦ γnf_ro↦ γnf_dom↦]") as "G".
    { rewrite view_join_later. iNext.
      iApply (view_join_intro_at with "[omol2↦ γnf_ro↦ γnf_dom↦] ⊒V2").
      have ? : V1' ⊔ V1'' ⊑ V2 ⊔ V1' by solve_lat.
      have ? : (V1' ⊔ V1'') ⊔ V2 = V2 ⊔ V1' by solve_lat.
      repeat iExists _. iFrame "NIγnf HistInv omol2↦ γnf_ro↦ γnf_dom↦". done. }
    iModIntro.

    iEval (rewrite decide_True; [|lia]) in "Linkl2".
    iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact Eqgenl2|].
    iDestruct "H" as (? n2 tval2 ? γn2 ninfo2) "(EINFO & ⊒el2@Vl2 & [%EV _] & _ & el2↪γwm & NIγn2 & %EQlocninfo2 &
      ninfof↦rcu & el2↦ₗγn2 & [%Leninfo2Vl2 %LTninfofninfo2] & _)".
    iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
    rewrite eVl2EV in EV. inversion EV. subst vl2 Vm. clear EV.

    iAssert (⌜ rlV !! ninfof.(node_aid) ⊑ Some genl2 ⌝)%I with "[-]" as %HrlVninfofgenl2.
    { destruct (rlV !! ninfof.(node_aid)) as [n|] eqn:Hn; [|iPureIntro; done].
      iAssert (⌜ n ≤ genl2 ⌝)%I with "[-]" as %LE; [|iPureIntro; done].
      iSimpl in "COND_Mnf0". iDestruct "COND_Mnf0" as (??) "[IDX [%EQ %eIN]]".
      inversion EQ. subst n0. clear EQ.
      iDestruct (mono_list_auth_idx_lookup with "Hγw2 IDX") as %He.
      iDestruct (big_sepS_elem_of _ _ e with "UBl2'") as "e≤el2"; [set_solver +eIN SubMnf0Mnf|].

      iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event n) (wr_event genl2) with "Ml2● e≤el2") as %Le.
      { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
      { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
      simpl in Le. iPureIntro. lia. }

    iDestruct (mono_list_lb_own_get with "Hγw2") as "#Hγw2◯".
    iDestruct (big_sepS_delete_2 with "[Ml2● HMwr2 Hγw2 Lastl2] Hnodes2") as "Hnodes2".
    { repeat iExists _. iFrame "Ml2● NIγnf RESl2@ninfof HMwr2".
      rewrite omo_insert_r_write_op !(@decide_True _ (ninfof.(node_key) ≠ ub)); [|lia..].
      iFrame "Hγw2 Lastl2 Linkl2". done. }

    (* Protect the next node *)
    iAssert (rcu.(RcuBlockInfo) γrdom n2 ninfo2.(node_aid) (harris_node_rtype γr γni γag lrdom))%I
      with "[-]" as "#BIγn2".
    { iDestruct (ReachableInv_NodeInfo with "Hγr2 NIγn2") as %γn2NI2.
      iDestruct (big_sepS_elem_of with "Hnodes2") as "H"; [exact γn2NI2|].
      iDestruct "H" as (???????) "(_ & _ & _ & NI & [%EQloc _] & _ & RES & _)".
      iDestruct (NodeInfo_agree_1 with "NIγn2 NI") as %<-. iClear "NI".
      rewrite EQlocninfo2 in EQloc. subst node.
      iDestruct "RES" as "(_ & _ & _ & _ & BI)".
      iDestruct (view_at_mono_2 _ V2 with "BI") as "BI'"; [solve_lat|].
      iDestruct (view_at_elim with "⊒V2 BI'") as "BI''".
      iEval (rewrite EQlocninfo2) in "BI''". iFrame "BI''". }
    iMod (rcu.(Guard_protect_RcuPointsTo) with "IRD G GBIγnf ninfof↦rcu BIγn2") as "H"; [solve_ndisj|done|].
    iDestruct "H" as "[G #GBIγn2]".

    (* Close the invariant *)
    iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 Hγni2 Hγag2 HLP2 HkN2 Hnodes2 SND2]") as "_".
    { repeat iExists _. iFrame "Hγg Hγr2 Hγkn2 Hγp2 Hγni2 Hγag2 HLP2 HkN2 Hnodes2 SInv2 SND2".
      iPureIntro. done. }

    iModIntro. wp_pures. wp_write.

    (* Prepare loop invariant for next iteration *)
    set p' := p ++ [Link γnf el2].
    iAssert (HHSLoopInv γr γni γag γk γko γrg γrdom lrdom p' M lc keyv)%I with "[lc↦ lc₁↦]" as "LInv".
    { iExists _,_,n2. iFrame.
      iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL;
      last iSplitL; last iSplitL; last iSplitL; last iSplitL.
      - iApply (PathConsistency_snoc with "PATH✓ []"); [done|]. iFrame "lif↦ₗγnf".
      - iApply big_sepL_snoc. iFrame "T✓".
        repeat iExists _. iFrame "M⊢Mnf UBl2'".
      - iDestruct "INITp" as (?) "[%Hlih Iγh']". iExists _. iFrame "Iγh'". iPureIntro.
        rewrite lookup_app_l; [done|]. apply lookup_lt_Some in Hlih. done.
      - iIntros (i j li lj) "(%Hli & %Hlj & %LTij)".
        apply lookup_lt_Some in Hlj as LTj. rewrite app_length /= in LTj.
        rewrite lookup_app_l in Hli; [|lia].
        destruct (decide (j = length p)) as [->|NEQj].
        + rewrite lookup_app_1_eq in Hlj. inversion Hlj. subst lj. clear Hlj.
          destruct (decide (i = length p - 1)) as [->|NEQi].
          * rewrite -last_lookup' LASTp in Hli. inversion Hli. subst li. clear Hli.
            repeat iExists _. iFrame "NIlif NIγnf". iPureIntro. lia.
          * rewrite last_lookup' in LASTp.
            iDestruct ("INCkey" $! i (length p - 1) with "[]") as "H".
            { iPureIntro. split_and!; try done. lia. }
            iDestruct "H" as (??) "(NIli & NIlif' & %LT)".
            iDestruct (NodeInfo_agree_1 with "NIlif NIlif'") as %<-. iClear "NIlif'".
            repeat iExists _. iFrame "NIli NIγnf". iPureIntro. lia.
        + rewrite lookup_app_l in Hlj; [|lia].
          iApply "INCkey". iPureIntro. split_and!; try done.
      - iExists (Link γnf el2),_. iFrame "NIγnf". iPureIntro.
        rewrite app_length /= Nat.add_sub lookup_app_1_eq. split; [done|]. lia.
      - iExists (Link γnf el2),(Link γnf el2),_,_,_,_,_. iFrame "NIγnf el2✓eVl2".
        iPureIntro. rewrite app_length /= Nat.add_sub lookup_app_1_eq last_snoc eVl2EV.
        split_and!; try done.
      - iIntros (i li li') "[%Hi %HSi]".
        apply lookup_lt_Some in HSi as LTSi. rewrite app_length /= in LTSi.
        rewrite lookup_app_l in Hi; [|lia].
        destruct (decide (i = length p - 1)) as [->|NEQi].
        + rewrite -last_lookup' LASTp in Hi. inversion Hi. subst li. clear Hi.
          rewrite Nat.sub_add in HSi; [|lia]. rewrite lookup_app_1_eq in HSi.
          inversion HSi. subst li'. clear HSi.
          repeat iExists _. iFrame "NIlif lif↪γwm".
          repeat iExists _. iFrame "lif✓eVlif". iPureIntro. rewrite eVlifEV. done.
        + rewrite lookup_app_l in HSi; [|lia].
          iApply "CONp". iPureIntro. split_and!; try done.
      - iDestruct (view_at_elim with "⊒V0' BIGp@V0'") as "BIGp".
        iApply big_sepL_snoc. iFrame "BIGp".
        repeat iExists _. iFrame "el2✓eVl2". iSplitL; last iSplitL.
        + repeat iExists _. iFrame "NIγnf Hγw2◯". iPureIntro.
          rewrite elem_of_list_lookup. by eexists.
        + iDestruct (view_at_elim with "⊒V2 ⊒iMnf'@V2") as "Seen".
          iExists _. iFrame "Seen". iApply big_sepS_singleton.
          iExists _. iFrame "el2=eln2". iPureIntro. set_solver-.
        + iApply monPred_in_mono; [|iFrame "⊒V2"]. simpl.
          rewrite eVl2EV /=. solve_lat.
      - iApply big_sepL_snoc. iFrame "BIG_GBI".
        repeat iExists _. iFrame "NIγnf". rewrite EQlocninfof. iFrame "BIγnf GBIγnf".
        repeat iExists _. iFrame "el2↪γwm NIγn2". rewrite EQlocninfo2. iFrame "BIγn2 GBIγn2".
      - iClear "#". rewrite drop_ge; [done|]. rewrite app_length /=. lia. }

    iDestruct (view_at_intro_incl with "LInv ⊒V2") as (V2') "(#⊒V2' & %LeV2V2' & LInv@V2')".
    iDestruct (view_at_mono_2 _ V2' with "SeenKey@V0'") as "SeenKey@V2'"; [solve_lat|].
    iApply ("IH" with "[] G HΦ LInv@V2' ⊒V2' SeenKey@V2'"). iPureIntro. solve_lat. }

  (* Current node has a key value not smaller than our goal. Stop the iteration here *)
  destruct (decide (ninfof.(node_key) = keyv)) as [EQninfofkeyv|NEQninfofkeyv].
  - (* Key values are equal. Now perform tag check *)
    rewrite bool_decide_false; [|lia].
    wp_pures. rewrite bool_decide_true; [|lia].
    wp_pure _ credit:"£". wp_pures. rewrite shift_0. wp_bind (!ᵃᶜ _)%E.

    (* Inv access 2 *)
    Local Opaque HarrisInternalInv.
    iInv "HInv" as "H" "Hclose".
    Local Transparent HarrisInternalInv.
    iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
    iDestruct "H" as (γkn2 γr2 γp2 γni2 γag2 lb2 ub2 γrdom2 lrdom2 kN2 LP2 LPN2 NI2 Mag2) "(Hγg' & Hγr2 &
      Hγkn2 & Hγp2 & Hγni2 & Hγag2 & HkN2 & Hnodes2 & HLP2 & #SInv2 & SND2 & (%VALdom2 & %VALLP2 & %SubLPN2NG2))".
    iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
    destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".

    iDestruct (ReachableInv_NodeInfo with "Hγr2 NIγnf") as %γnfNI2.
    iDestruct (big_sepS_delete with "Hnodes2") as "[H Hnodes2]"; [exact γnfNI2|].
    iDestruct "H" as (? γls2 El2 omol2 mol2 ninfo2 Mwr2) "(Ml2● & HMwr2 & %VALdomMwr2 & #NIγnf' &
      [%EQlocninfof' _] & Hγw2 & #RESl2@ninfof & #Linkl2 & Lastl2)".
    iDestruct (NodeInfo_agree_1 with "NIγnf NIγnf'") as %<-. iClear "NIγnf'".
    rewrite EQlocninfof in EQlocninfof'. subst node.
    iDestruct (view_at_elim with "⊒V0' ⊒Mnf0@V0'") as "⊒Mnf0".

    (* Apply `traverse_step_pre` on the head location before acquire read *)
    have keyvkN2 : keyv ∈ dom kN2 by apply VALdom2.
    rewrite elem_of_dom in keyvkN2. destruct keyvkN2 as [x kN2keyv].
    iDestruct (big_sepM_lookup_acc with "HkN2") as "[H HkN2]"; [exact kN2keyv|].
    iDestruct "H" as (???? E2 omo2 ES2 GL2) "(-> & #keyv↪γ' & Mkeyv● & OEI2 & %COND_ES2 & H)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
    inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".

    iDestruct (OmoAuth_OmoEview with "Mkeyv● ⊒M") as %VAL_M_E2.
    iDestruct (traverse_step_pre with "OEI2 ⊒M ⊒Mnf0") as (Mnf) "(%SubMnf0Mnf & #⊒Mnf & #M⊢Mnf)".
    { rewrite elem_of_subseteq. intros e eM.
      apply VAL_M_E2 in eM as E2e. rewrite -COND_ES2 in E2e. done. }
    iDestruct ("HkN2" with "[Mkeyv● OEI2 H]") as "HkN2".
    { repeat iExists _. iFrame "Mkeyv● keyv↪γ OEI2 H". iPureIntro. split_and!; try done. }

    iMod (rcu.(Guard_acc) with "GBIγnf G") as "H"; [solve_ndisj|].
    iDestruct "H" as (V1') "[RES RESreturn]".
    iDestruct (view_join_elim' with "RES ⊒V1") as (V1'') "(#⊒V1'' & %LeV1V1'' & RES)".
    iEval (rewrite view_at_later) in "RES".
    iDestruct "RES" as (??) "(>NI & >%EQaid & _ & >omol2↦ & >γnf_ro↦ & >γnf_dom↦)".
    iEval (rewrite view_at_objective_iff) in "NI".
    iDestruct (NodeInfo_agree_2 with "NIγnf NI") as %[<- <-]; [done|]. clear EQaid. iClear "NI".

    iDestruct "⊒Mnf" as (iMnf) "[⊒iMnf COND_iMnf]".
    wp_apply (append_only_loc_acquire_read with "[$Ml2● $omol2↦ $⊒iMnf $⊒V1'']"); [solve_ndisj|].
    iIntros (el2 genl2 vl2 Vl2 V2 eVl2 eVln2)
      "(Pures & Ml2● & _ & #UBl2 & #el2✓eVl2 & #eln2✓eVln2 & #el2=eln2 & #⊒V2 & #⊒iMnf'@V2 & omol2↦)".
    iDestruct "Pures" as %(Eqgenl2 & eVl2EV & LeV1''Vl2V2 & eVln2EV & eVln2SYNC).
    iDestruct (SeenEdges_post_get with "UBl2 ⊒iMnf'@V2 eln2✓eVln2 COND_iMnf") as "[UBl2' ⊒Mnf'@V2]".

    iMod ("RESreturn" with "[omol2↦ γnf_ro↦ γnf_dom↦]") as "G".
    { rewrite view_join_later. iNext.
      iApply (view_join_intro_at with "[omol2↦ γnf_ro↦ γnf_dom↦] ⊒V2").
      have ? : V1' ⊔ V1'' ⊑ V2 ⊔ V1' by solve_lat.
      have ? : (V1' ⊔ V1'') ⊔ V2 = V2 ⊔ V1' by solve_lat.
      repeat iExists _. iFrame "NIγnf HistInv omol2↦ γnf_ro↦ γnf_dom↦". done. }
    iModIntro.

    iEval (rewrite decide_True; [|lia]) in "Linkl2".
    iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact Eqgenl2|].
    iDestruct "H" as (? n2 tval2 ? γn2 ninfo2) "(EINFO & ⊒el2@Vl2 & [%EV _] & _ & el2↪γwm & NIγn2 & %EQlocninfo2 &
      ninfof↦rcu & el2↦ₗγn2 & [%Leninfo2Vl2 %LTninfofninfo2] & _)".
    iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
    rewrite eVl2EV in EV. inversion EV. subst vl2 Vm. clear EV.

    iDestruct (mono_list_lb_own_get with "Hγw2") as "#Hγw2◯".
    iDestruct (big_sepS_delete_2 with "[Ml2● Hγw2 HMwr2 Lastl2] Hnodes2") as "Hnodes2".
    { repeat iExists _. iFrame "Ml2● NIγnf HMwr2 RESl2@ninfof".
      rewrite omo_insert_r_write_op !(@decide_True _ (ninfof.(node_key) ≠ ub)); [|lia..].
      iFrame "Hγw2 Lastl2 Linkl2". done. }

    iDestruct (harris_find_post_get rcuN rcu V0' V2 genl2 false p (length p - 1)
      with "LInvInt@V0' ⊒V2 ⊒M ⊒Mh0 [] keyv↪γ Hγr2 HkN2 Hnodes2 [] Hγw2◯ NIlif lif↪γwm lif↦ₗγnf
      NIγnf el2✓eVl2 M⊢Mnf UBl2' RESl2@ninfof [] Iγh NIγh") as "#Post".
    { solve_lat. } { rewrite eVl2EV. done. } { solve_lat. } { rewrite decide_True; [|lia]. solve_lat. }
    { lia. } { lia. } { done. } { done. } { done. } { done. }
    { iFrame "⊒Mnf0@V0'". } { rewrite !(@decide_True _ (ninfof.(node_key) ≠ ub)); [|lia..]. iFrame "Linkl2". }
    { iExists _. iFrame "⊒el2@Vl2". iApply view_at_objective_iff.
      iApply big_sepS_singleton. iExists el2. iSplitL; [|iPureIntro; set_solver-].
      iApply (OmoEq_get_from_Einfo with "el2✓eVl2"). }

    (* Close the invariant *)
    iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 Hγni2 Hγag2 HLP2 HkN2 Hnodes2 SND2]") as "_".
    { repeat iExists _. iFrame "Hγg Hγr2 Hγkn2 Hγp2 Hγni2 Hγag2 HLP2 HkN2 Hnodes2 SInv2 SND2".
      iPureIntro. done. }

    iModIntro. wp_pures. rewrite (bool_decide_true (keyv = ninfof.(node_key))); [|lia]. simpl.
    destruct (decide (tval2 = 0%Z)) as [->|NEQtval2].
    + simpl. iDestruct "Post" as (??????????) "(H1 & H2 & H3 & H4 & H5 & H6 & % & CASE)".
      iApply "HΦ". simpl. iFrame "⊒V2 lc↦ lc₁↦ H1 H2 H3 H4 H5 H6 G SeenKey@V0' CASE".
      iPureIntro. des. split_and!; try done.
      clear -LeV0V0' LeV0'V0''' LeV0'''V1 LeV1V1'' LeV1''Vl2V2. solve_lat.
    + rewrite bool_decide_false; [|lia].
      iDestruct "Post" as (??????????) "(H1 & H2 & H3 & H4 & H5 & H6 & % & CASE)".
      iApply "HΦ". simpl. iFrame "⊒V2 lc↦ lc₁↦ H1 H2 H3 H4 H5 H6 G SeenKey@V0' CASE".
      iPureIntro. des. split_and!; try done.
      clear -LeV0V0' LeV0'V0''' LeV0'''V1 LeV1V1'' LeV1''Vl2V2. solve_lat.
  - (* This case is when keyv < ninfof.(node_key). We terminate immediately without tag check *)
    iClear "IH". wp_apply wp_fupd. rewrite bool_decide_false; [|lia].
    wp_pure _ credit:"£". wp_pures. rewrite bool_decide_false; [|lia]. wp_pures.

    (* Inv access 2 *)
    Local Opaque HarrisInternalInv.
    iInv "HInv" as "H" "Hclose".
    Local Transparent HarrisInternalInv.
    iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
    iDestruct "H" as (γkn2 γr2 γp2 γni2 γag2 lb2 ub2 γrdom2 lrdom2 kN2 LP2 LPN2 NI2 Mag2) "(Hγg' & Hγr2 &
      Hγkn2 & Hγp2 & Hγni2 & Hγag2 & HkN2 & Hnodes2 & HLP2 & #SInv2 & SND2 & (%VALdom2 & %VALLP2 & %SubLPN2NG2))".
    iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
    destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".

    have keyvkN2 : keyv ∈ dom kN2 by apply VALdom2.
    rewrite elem_of_dom in keyvkN2. destruct keyvkN2 as [x kN2keyv].
    iDestruct (big_sepM_lookup_acc with "HkN2") as "[H HkN2]"; [exact kN2keyv|].
    iDestruct "H" as (???? E2 omo2 ES2 GL2) "(-> & #keyv↪γ' & Mkeyv● & OEI2 & %COND_ES2 & H)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
    inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".
    iDestruct (view_at_elim with "⊒V0' ⊒Mnf0@V0'") as "⊒Mnf0".

    iCombine "⊒M ⊒Mnf0" as "RES".
    iDestruct (view_at_intro_incl with "RES ⊒V1") as (V2) "(#⊒V2 & %LeV1V2 & [#⊒M@V2 #⊒Mnf0@V2])".
    iClear "RES".

    iDestruct (OmoAuth_OmoEview with "Mkeyv● ⊒M") as %VAL_M_E2.
    iAssert (@{V2} ∃ Mnf, ⌜ {[0]} ⊆ Mnf ⌝ ∗ SeenEdges γnf Mnf ∗ Matched γko γnf M Mnf)%I
      with "[-]" as (Mnf) "(%SubMnf0Mnf & #⊒Mnf@V2 & #M⊢Mnf)".
    { iDestruct (view_at_objective_iff _ V2 with "OEI2") as "OEI2".
      iCombine "OEI2 ⊒M@V2 ⊒Mnf0@V2" as "RES".
      iApply (view_at_mono with "RES"); [done|].
      iIntros "(OEI2 & #⊒M & #⊒Mnf0)".
      iDestruct (traverse_step_pre with "OEI2 ⊒M ⊒Mnf0") as (Mnf) "(%SubMnf0Mnf & #⊒Mnf & #M⊢Mnf)".
      { rewrite elem_of_subseteq. intros e eM.
        apply VAL_M_E2 in eM as E2e. rewrite -COND_ES2 in E2e. done. }
      iExists _. iFrame "⊒Mnf M⊢Mnf". iPureIntro. done. }
    iEval (rewrite view_at_objective_iff) in "M⊢Mnf".

    iDestruct ("HkN2" with "[Mkeyv● OEI2 H]") as "HkN2".
    { repeat iExists _. iFrame "Mkeyv● keyv↪γ OEI2 H". iPureIntro. split_and!; try done. }

    iDestruct "⊒Mnf@V2" as (iMnf) "[⊒iMnf@V2 COND_iMnf]".
    iEval (rewrite view_at_objective_iff) in "COND_iMnf".
    iDestruct (OmoEview_latest_elem_obj with "⊒iMnf@V2") as (enf) "[UBenf %enfiMnf]".

    iDestruct (ReachableInv_NodeInfo with "Hγr2 NIγnf") as %γnfNI2.
    iDestruct (big_sepS_delete with "Hnodes2") as "[H Hnodes2]"; [exact γnfNI2|].
    iDestruct "H" as (? γls2 El2 omol2 mol2 ninfo2 Mwr2) "(Ml2● & HMwr2 & %VALdomMwr2 & #NIγnf' &
      [%EQlocninfof' _] & Hγw2 & #RESl2@ninfof & #Linkl2 & Lastl2)".
    iDestruct (NodeInfo_agree_1 with "NIγnf NIγnf'") as %<-. iClear "NIγnf'".
    rewrite EQlocninfof in EQlocninfof'. subst node.
    iDestruct (mono_list_lb_own_get with "Hγw2") as "#Hγw2◯".

    iDestruct (OmoAuth_Linearizable with "Ml2●") as %OMO_GOODl2.
    iDestruct (OmoAuth_OmoEview_obj with "Ml2● ⊒iMnf@V2") as %VALmnf.
    apply VALmnf in enfiMnf as Henf.
    eapply lookup_omo_surjective in Henf as H; [|done]. destruct H as [eidx Heidx].
    have [el2 Hel2] : is_Some (lookup_omo omol2 (wr_event (gen_of eidx))).
    { rewrite /lookup_omo lookup_lt_is_Some fmap_length.
      apply lookup_omo_lt_Some in Heidx. done. }
    eapply lookup_omo_event_valid in Hel2 as Hel2'; [|done].
    iDestruct (OmoEinfo_get' with "Ml2●") as (eVl2) "#el2✓eVl2"; [exact Hel2'|].
    rewrite lookup_omo_wr_event in Hel2.

    iAssert (OmoEq γnf enf el2)%I with "[-]" as "#enf=el2".
    { rewrite -lookup_omo_wr_event in Hel2. iApply (OmoEq_get with "Ml2●"); try done. }

    iDestruct (big_sepS_delete_2 with "[Ml2● Hγw2 HMwr2 Lastl2] Hnodes2") as "Hnodes2".
    { repeat iExists _. iFrame "Ml2● NIγnf HMwr2 Hγw2 RESl2@ninfof Linkl2 Lastl2". done. }

    iAssert (∃ oloc tval2 Vl2, ⌜ loc_event_msg eVl2.(omo_event.type) = (#(oloc &ₜ tval2), Vl2) ⌝)%I
      with "[-]" as (???) "%eVl2EV".
    { destruct (decide (ninfof.(node_key) ≠ ub)).
      - iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact Hel2|].
        iDestruct "H" as (??????) "(EINFO & _ & [%EV _] & _)".
        iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-.
        iExists _,_,_. iPureIntro. rewrite EV. done.
      - iDestruct "Linkl2" as (?) "[EINFO [%Hwr %EV]]".
        rewrite Hwr in Hel2. destruct (gen_of eidx); [|done]. inversion Hel2. subst el2. clear Hel2.
        iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
        iExists _,_,_. iPureIntro. rewrite EV. done. }

    iAssert (OmoUB γnf Mnf el2)%I with "[-]" as "#UBel2".
    { iApply big_sepS_forall. iIntros (e eIN).
      iDestruct (big_sepS_elem_of with "COND_iMnf") as "H"; [exact eIN|].
      iDestruct "H" as (e') "[e=e' %e'IN]".
      iDestruct (big_sepS_elem_of with "UBenf") as "e'≤enf"; [exact e'IN|].
      iDestruct (OmoEq_Le_trans with "e=e' e'≤enf") as "e≤enf".
      iApply (OmoLe_Eq_trans with "e≤enf enf=el2"). }

    iDestruct (harris_find_post_get rcuN rcu V0' V2 (gen_of eidx) false p (length p - 1)
      with "LInvInt@V0' ⊒V2 ⊒M ⊒Mh0 [] keyv↪γ Hγr2 HkN2 Hnodes2 [] Hγw2◯ NIlif lif↪γwm lif↦ₗγnf
      NIγnf el2✓eVl2 M⊢Mnf UBel2 RESl2@ninfof [] Iγh NIγh") as "#Post".
    { solve_lat. } { rewrite eVl2EV. done. } { solve_lat. } { rewrite decide_False; [|lia]. done. }
    { lia. } { lia. } { done. } { done. } { done. } { done. }
    { iFrame "⊒Mnf0@V0'". } { iFrame "Linkl2". }
    { iExists _. iFrame "⊒iMnf@V2". iApply view_at_objective_iff.
      iApply big_sepS_singleton. iExists enf. iSplitL; [|iPureIntro; done].
      iApply (OmoEq_sym with "enf=el2"). }

    (* Close the invariant *)
    iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 Hγni2 Hγag2 HLP2 HkN2 Hnodes2 SND2]") as "_".
    { repeat iExists _. iFrame "Hγg Hγr2 Hγkn2 Hγp2 Hγni2 Hγag2 HLP2 HkN2 Hnodes2 SInv2 SND2".
      iPureIntro. done. }

    iModIntro. rewrite (bool_decide_false (keyv = ninfof.(node_key))); [|lia]. simpl.
    iDestruct "Post" as (??????????) "(H1 & H2 & H3 & H4 & H5 & H6 & % & CASE)".
    iApply "HΦ". simpl. iFrame "⊒V2 lc↦ lc₁↦ H1 H2 H3 H4 H5 H6 G SeenKey@V0' CASE".
    iPureIntro. des. split_and!; try done.
    clear -LeV0V0' LeV0'V0''' LeV0'''V1 LeV1V2. solve_lat.
Qed.

End Harris_herlihy_shavit_find.
