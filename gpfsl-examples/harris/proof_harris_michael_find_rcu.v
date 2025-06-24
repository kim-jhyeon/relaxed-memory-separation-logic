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

Section Harris_michael_find.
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

Definition HMLoopInv γr γni γag γk γko γrg γrdom lrdom p M lic keyv : vProp :=
  ∃ np nf np_next pidx,
    HLoopInvInternal rcuN rcu p pidx γr γni γag γk γko M keyv γrg γrdom lrdom np np_next nf ∗
    lic ↦ #np ∗ (lic >> 1) ↦ #nf.

Lemma harris_michael_find_spec :
  harris_find_spec_strong' N rcuN rcu (harris_michael_find rcu).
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

  iIntros (Φ) "!> (lc↦ & lc₁↦ & G) HΦ". iLöb as "IH1". (* Outer Löb induction *)

  wp_lam. wp_apply wp_new; [done|lia|done|].
  iIntros (lic) "([†lic|%] & lic↦ & _)"; [|lia]. wp_pures.
  rewrite !own_loc_na_vec_cons !shift_0 !shift_lblock_assoc /=.
  iDestruct "lic↦" as "(lic↦ & lic₁↦ & lic₂↦ & _)".
  wp_read. wp_write. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_write.

  iAssert (∃ p, HMLoopInv γr γni γag γk γko γrg γrdom lrdom p M lic keyv)%I
    with "[lic↦ lic₁↦ ]" as (p) "LInv".
  { iExists [li_init]. repeat iExists _. iFrame "LInvInnerInit". iFrame. }
  iCombine "LInv SeenKey" as "RES".
  Local Opaque SeenKey.
  iDestruct (view_at_intro_incl with "RES ⊒V0") as (V0') "(#⊒V0' & %LeV0V0' & [LInv@V0' #SeenKey@V0'])".
  Local Transparent SeenKey.

  iLöb as "IH2" forall (p V0' LeV0V0') "⊒V0' SeenKey@V0'".
  iDestruct "LInv@V0'" as (????) "(#LInvInt@V0' & lic↦ & lic₁↦)".
  iPoseProof "LInvInt@V0'" as "(PATH✓ & T✓ & INITp & INCkey & LTkeyv & H & CONp & BIGp@V0' & #BIG_GBI@V0' & #BIG_marked)".
  iEval (rewrite view_at_objective_iff) in "PATH✓ T✓ INITp INCkey LTkeyv H CONp BIG_marked".
  iDestruct (view_at_elim with "⊒V0' BIG_GBI@V0'") as "BIG_GBI". iClear "BIG_GBI@V0'".
  iDestruct "H" as (?? ninfolip eVlip eVlif tvalip tvalif) "(NIlip & lip✓eVlip & lif✓eVlif &
    (%Hpidx & %LASTp & %EQlocninfolip & %eVlipEV & %eVlifEV))".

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

  iDestruct (view_at_elim with "⊒V0' lic₁↦") as "lic₁↦".
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_pure _ credit:"£". wp_pures.
  rewrite shift_0. wp_bind (!ᵃᶜ _)%E.

  (* Inv access 1 *)
  Local Opaque HarrisInternalInv.
  iInv "HInv" as "H" "Hclose".
  Local Transparent HarrisInternalInv.
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (γkn1 γr1 γp1 γni1 γag1 lb1 ub1 γrdom1 lrdom1 kN1 LP1 LPN1 NI1 Mag1) "(Hγg' & Hγr1 &
    Hγkn1 & Hγp1 & Hγni1 & Hγag1 & HkN1 & Hnodes1 & HLP1 & #SInv1 & SND1 & (%VALdom1 & %VALLP1 & %SubLPN1NG1))".
  iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
  destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".

  iAssert (∃ γnf ninfolif ninfof,
    NodeInfo γr γni γag lif.(node) ninfolif ∗
    NodeInfo γr γni γag γnf ninfof ∗
    ⎡lif.(eid) ↪[ninfolif.(node_γwm)]□ γnf⎤ ∗
    LinkPointsTo γr lif γnf ∗
    ⌜ ninfof.(node_loc) = nf ∧ ninfof.(base_view) ⊑ V0'
    ∧ (ninfolif.(node_key) < ninfof.(node_key))%Z ⌝)%I
    with "[-]" as (???) "(#NIlif & #NIγnf & #lif↪γwm & #lif↦ₗγnf & (%EQlocninfof & %LeninfofV0' & %LTkeyninfolifninfof))".
  { rewrite last_lookup' in LASTp.
    iDestruct (big_sepL_lookup_obj with "BIGp@V0'") as "H"; [done|].
    iDestruct "H" as (?) "(WRlif & EINFO & _ & ⊒eVlif@V0')".
    iEval (rewrite view_at_objective_iff) in "WRlif EINFO".
    iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".

    iDestruct "WRlif" as (ninfolif ?) "(NIlif & Hγw◯ & %lifIN)".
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
    repeat iExists _. iFrame "NIγnf NIlif lif↪γwm". iSplitR; [destruct lif; iFrame "lif↦ₗγnf"|].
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
  iDestruct (big_sepL_lookup with "BIG_GBI") as "H"; [rewrite last_lookup' in LASTp; exact LASTp|].
  iDestruct "H" as (?) "(NIlif' & BIlif & GBIlif & (%&%& lif↪γwm' & NIγnf' & _ & GBIγnf))".
  iDestruct (NodeInfo_agree_1 with "NIlif NIlif'") as %<-. iClear "NIlif'".
  iDestruct (ghost_map_elem_agree with "lif↪γwm lif↪γwm'") as %<-. iClear "lif↪γwm'".
  iDestruct (NodeInfo_agree_1 with "NIγnf NIγnf'") as %<-. iClear "NIγnf'".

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
  have keyvkN1 : keyv ∈ dom kN1 by apply VALdom1.
  rewrite elem_of_dom in keyvkN1. destruct keyvkN1 as [x kN1keyv].
  iDestruct (big_sepM_lookup_acc with "HkN1") as "[H HkN1]"; [exact kN1keyv|].
  iDestruct "H" as (???? E1 omo1 ES1 GL1) "(-> & #keyv↪γ' & Mkeyv● & OEI1 & %COND_ES1 & H)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".

  iDestruct (OmoAuth_OmoEview with "Mkeyv● ⊒M") as %VAL_M_E1.
  iDestruct (traverse_step_pre with "OEI1 ⊒M ⊒Mnf0") as (Mnf) "(%SubMnf0Mnf & #⊒Mnf & #M⊢Mnf)".
  { rewrite elem_of_subseteq. intros e eM.
    apply VAL_M_E1 in eM as E1e. rewrite -COND_ES1 in E1e. done. }
  iDestruct ("HkN1" with "[Mkeyv● OEI1 H]") as "HkN1".
  { repeat iExists _. iFrame "Mkeyv● keyv↪γ OEI1 H". iPureIntro. split_and!; try done. }

  iMod (rcu.(Guard_acc) with "GBIγnf G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V0'') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V0'") as (V0''') "(#⊒V0''' & %LeV0'V0''' & RES)".
  iEval (rewrite view_at_later) in "RES".
  iDestruct "RES" as (??) "(>NI & >%EQaid & #HistInv & >omol1↦ & >γnf_ro↦ & >γnf_dom↦)".
  iEval (rewrite view_at_objective_iff) in "NI HistInv".
  iDestruct (NodeInfo_agree_2 with "NIγnf NI") as %[<- <-]; [done|]. clear EQaid. iClear "NI".
  rewrite EQlocninfof.

  iDestruct "⊒Mnf" as (iMnf) "[⊒iMnf COND_iMnf]".
  wp_apply (append_only_loc_acquire_read with "[$Ml1● $omol1↦ $⊒iMnf $⊒V0''']"); [solve_ndisj|].
  iIntros (el1 genl1 vl1 Vl1 V1 eVl1 eVln1)
    "(Pures & Ml1● & _ & #UBl1 & #el1✓eVl1 & #eln1✓eVln1 & #el1=eln1 & #⊒V1 & #⊒iMnf'@V1 & omol1↦)".
  iDestruct "Pures" as %(Eqgenl1 & eVl1EV & LeV0'''Vl1V1 & eVln1EV & eVln1SYNC).
  iDestruct (SeenEdges_post_get with "UBl1 ⊒iMnf'@V1 eln1✓eVln1 COND_iMnf") as "[UBl1' ⊒Mnf'@V1]".

  iMod ("RESreturn" with "[omol1↦ γnf_ro↦ γnf_dom↦]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omol1↦ γnf_ro↦ γnf_dom↦] ⊒V1").
    have ? : V0'' ⊔ V0''' ⊑ V1 ⊔ V0'' by solve_lat.
    have ? : (V0'' ⊔ V0''') ⊔ V1 = V1 ⊔ V0'' by solve_lat.
    repeat iExists _. iFrame "NIγnf HistInv omol1↦ γnf_ro↦ γnf_dom↦". done. }
  iModIntro.

  iAssert (⌜ rlV !! ninfof.(node_aid) ⊑ Some genl1 ⌝)%I with "[-]" as %HrlVninfofgenl1.
  { destruct (rlV !! ninfof.(node_aid)) as [n|] eqn:Hn; [|iPureIntro; done].
    iAssert (⌜ n ≤ genl1 ⌝)%I with "[-]" as %LE; [|iPureIntro; done].
    iSimpl in "COND_Mnf0". iDestruct "COND_Mnf0" as (??) "[IDX [%EQ %eIN]]".
    inversion EQ. subst n0. clear EQ.
    iDestruct (mono_list_auth_idx_lookup with "Hγw1 IDX") as %He.
    iDestruct (big_sepS_elem_of _ _ e with "UBl1'") as "e≤el1"; [set_solver +eIN SubMnf0Mnf|].

    iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event n) (wr_event genl1) with "Ml1● e≤el1") as %Le.
    { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
    { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
    simpl in Le. iPureIntro. lia. }

  iDestruct (mono_list_lb_own_get with "Hγw1") as "#Hγw1◯".
  iDestruct (big_sepS_delete_2 with "[Ml1● Lastl1 Hγw1 HMwr1] Hnodes1") as "Hnodes1".
  { repeat iExists _. iFrame "NIγnf Ml1● HMwr1". rewrite omo_insert_r_write_op.
    iFrame "Lastl1 Linkl1 Hγw1 RESl1@ninfof". iPureIntro. split_and!; try done. }

  iAssert (∃ oloc tval, ⌜ vl1 = #(oloc &ₜ tval) ⌝ ∗
    ( (⌜ tval = 0%Z ∧ (keyv ≤ ninfof.(node_key))%Z ⌝ ∗
        harris_find_post rcuN rcu γr γni γag γk γks γkg γrg γrdom lrdom keyv np nf
          (bool_decide (keyv = ninfof.(node_key)) && bool_decide (0%Z = 0%Z)) M V1 true)
    ∨ (⌜ ninfof.(node_key) ≠ ub ∧ ((tval = 0%Z ∧ (ninfof.(node_key) < keyv)%Z) ∨ tval = 1%Z) ⌝)))%I with "[-]" as (??) "[-> #CASE]".
  { destruct (decide (ninfof.(node_key) = ub)) as [EQninfofub|NEQninfofub].
    - iEval (rewrite decide_False; [|lia]) in "Linkl1".
      iDestruct "Linkl1" as (?) "[EINFO [%Hwr %EV]]".
      rewrite Hwr in Eqgenl1. destruct genl1; [|done]. inversion Eqgenl1. subst el1. clear Eqgenl1.
      iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
      rewrite eVl1EV /= in EV. inversion EV. subst vl1 Vl1. iExists None,0%Z. iSplit; [done|].
      iLeft. iSplit. { iPureIntro. split; [done|]. lia. }

      iApply (harris_find_post_get rcuN rcu V0' V1 0 _ p pidx
        with "LInvInt@V0' ⊒V1 ⊒M ⊒Mh0 [] keyv↪γ Hγr1 HkN1 Hnodes1 [] Hγw1◯ NIlif lif↪γwm lif↦ₗγnf
        NIγnf el1✓eVl1 M⊢Mnf UBl1' RESl1@ninfof [] Iγh NIγh").
      { solve_lat. } { rewrite eVl1EV. done. } { solve_lat. } { rewrite decide_False; [|lia]. done. }
      { lia. } { lia. } { done. } { by rewrite Hwr. } { done. } { done. }
      + iFrame "⊒Mnf0@V0'".
      + rewrite (@decide_False _ (ninfof.(node_key) ≠ ub)); [|lia].
        repeat iExists _. iFrame "el1✓eVl1". iPureIntro. rewrite eVl1EV. done.
      + iFrame "⊒Mnf0@V0'".
    - iEval (rewrite decide_True; [|lia]) in "Linkl1".
      iDestruct (big_sepL_lookup with "Linkl1") as "H"; [exact Eqgenl1|].
      iDestruct "H" as (??????) "(EINFO & _ & [%EV %CASEtval] & _)".
      iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
      rewrite eVl1EV in EV. inversion EV. subst vl1 Vl1. clear EV.
      iExists _,_. iSplit; [done|]. des; subst tval; last first.
      { iRight. iPureIntro. split; [lia|]. by right. }

      destruct (decide (ninfof.(node_key) < keyv)%Z) as [LTninfofkeyv|LEkeyvninfof].
      { iRight. iPureIntro. split; [lia|]. by left. }

      iLeft. iSplit. { iPureIntro. split; [done|]. lia. }

      iApply (harris_find_post_get rcuN rcu V0' V1 genl1 _ p pidx
        with "LInvInt@V0' ⊒V1 ⊒M ⊒Mh0 [] keyv↪γ Hγr1 HkN1 Hnodes1 [] Hγw1◯ NIlif lif↪γwm lif↦ₗγnf
        NIγnf el1✓eVl1 M⊢Mnf UBl1' RESl1@ninfof [] Iγh NIγh").
      { solve_lat. } { rewrite eVl1EV. done. } { solve_lat. }
      { destruct (decide (ninfof.(node_key) = keyv)); [solve_lat|done]. }
      { lia. } { lia. } { done. } { done. } { done. } { done. }
      + iFrame "⊒Mnf0@V0'".
      + rewrite (@decide_True _ (ninfof.(node_key) ≠ ub)); [|lia]. iFrame "Linkl1".
      + iExists _. iFrame "⊒iMnf'@V1". iApply view_at_objective_iff.
        iApply big_sepS_singleton. iExists _. iFrame "el1=eln1". iPureIntro. set_solver-. }
  iEval (rewrite /= andb_comm /=) in "CASE".

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγr1 Hγkn1 Hγp1 Hγni1 Hγag1 HLP1 HkN1 Hnodes1 SND1]") as "_".
  { repeat iExists _. iFrame "Hγg Hγr1 Hγkn1 Hγp1 Hγni1 Hγag1 HLP1 HkN1 Hnodes1 SInv1 SND1".
    iPureIntro. done. }
  iDestruct (view_at_elim with "⊒V0' lic↦") as "lic↦".

  iModIntro. wp_pures. destruct (decide (tval = 0%Z)) as [->|NEQtval0]; last first.
  { (* Read tagged pointer. Try physical deletion *)
    iDestruct "CASE" as "[[[-> _] _]|[%NEQninfofub [[-> %LTninfofkeyv]|->]]]"; [done..|].
    rewrite (bool_decide_false (1%Z = 0%Z)); [|done]. wp_pure _ credit:"£". wp_pures.
    rewrite shift_0. wp_read. wp_bind (casʳᵃ(_,_,_))%E.

    iEval (rewrite decide_True; [|lia]) in "Linkl1".
    iDestruct (big_sepL_lookup with "Linkl1") as "H"; [exact Eqgenl1|].
    iDestruct "H" as (? n1 ?? γn1 ninfo1) "(EINFO & ⊒el1@Vl1 & [%EV _] & _ & el1↪γwm & NIγn1 & %EQlocninfo1 &
      ninfof↦rcu & el1↦ₗγn1 & [%Leninfo1Vl1 %LTninfofninfo1] & _)".
    iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
    rewrite eVl1EV in EV. inversion EV. subst oloc tval Vm. clear EV.

    (* Inv access 2 *)
    Local Opaque HarrisInternalInv.
    iInv "HInv" as "H" "Hclose".
    Local Transparent HarrisInternalInv.
    iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
    iDestruct "H" as (γkn2 γr2 γp2 γni2 γag2 lb2 ub2 γrdom2 lrdom2 kN2 LP2 LPN2 NI2 Mag2) "(Hγg' & Hγr2 &
      Hγkn2 & Hγp2 & Hγni2 & Hγag2 & HkN2 & Hnodes2 & HLP2 & #SInv2 & SND2 & (%VALdom2 & %VALLP2 & %SubLPN2NG2))".
    iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
    destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".
    iDestruct (LP_basic_info_get with "Hγr2 Hnodes2 HLP2 SInv2") as "#LPBI2".

    (* We first protect the node that we've previously read *)
    iAssert (rcu.(RcuBlockInfo) γrdom n1 ninfo1.(node_aid) (harris_node_rtype γr γni γag lrdom))%I
      with "[-]" as "#BIγn1".
    { iDestruct (ReachableInv_NodeInfo with "Hγr2 NIγn1") as %γn1NI2.
      iDestruct (big_sepS_elem_of with "Hnodes2") as "H"; [exact γn1NI2|].
      iDestruct "H" as (???????) "(_ & _ & _ & NI & [%EQloc _] & _ & RES & _)".
      iDestruct (NodeInfo_agree_1 with "NIγn1 NI") as %<-. iClear "NI".
      rewrite EQlocninfo1 in EQloc. subst node.
      iDestruct "RES" as "(_ & _ & _ & _ & BI)".
      iDestruct (view_at_mono_2 _ V1 with "BI") as "BI'"; [solve_lat|].
      iDestruct (view_at_elim with "⊒V1 BI'") as "BI''".
      iEval (rewrite EQlocninfo1) in "BI''". iFrame "BI''". }
    iMod (rcu.(Guard_protect_RcuPointsTo) with "IRD G GBIγnf ninfof↦rcu BIγn1") as "H"; [solve_ndisj|done|].
    iDestruct "H" as "[G #GBIγn1]".

    iAssert (⌜ ninfolip.(base_view) ⊑ V0' ⌝)%I with "[-]" as %LeninfolipV0'.
    { destruct (decide (pidx = 0)) as [->|NEQpidx].
      - iDestruct "INITp" as (?) "[%Hlih Iγh']".
        rewrite Hlih in Hpidx. inversion Hpidx. subst lip. clear Hpidx.
        iDestruct (InitNode_agree with "Iγh Iγh'") as %->. iClear "Iγh'".
        iDestruct (NodeInfo_agree_1 with "NIγh NIlip") as %<-. iClear "NIlip".
        iPureIntro. solve_lat.
      - apply lookup_lt_Some in Hpidx as LTpidx.
        have [plip Hppidx] : is_Some (p !! (pidx - 1)).
        { rewrite lookup_lt_is_Some. lia. }

        iDestruct (big_sepL_lookup_obj with "BIGp@V0'") as "H"; [exact Hppidx|].
        iDestruct "H" as (eVplip) "(WRplip & plip✓eVplip & _ & ⊒eVplip@V0')".
        iEval (rewrite view_at_objective_iff) in "WRplip plip✓eVplip".
        iDestruct "WRplip" as (ninfoplip ?) "(NIplip & Hγw◯ & %plipIN)".
        rewrite elem_of_list_lookup in plipIN. destruct plipIN as [gen Hgen].
        iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDX"; [exact Hgen|].

        iDestruct (ReachableInv_NodeInfo with "Hγr2 NIplip") as %plipNI2.
        iDestruct (big_sepS_elem_of with "Hnodes2") as "H"; [exact plipNI2|].
        iDestruct "H" as (pnp ??????) "(_ & _ & _ & NI & _ & Hγw & _ & #Link & _)".
        iDestruct (NodeInfo_agree_1 with "NIplip NI") as %<-. iClear "NI".
        iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hgen'.

        iDestruct ("CONp" $! (pidx - 1) with "[]") as "H".
        { iPureIntro. rewrite Nat.sub_add; [|lia]. done. }
        iDestruct "H" as (?) "(NI & plip↪γwm & (%&%&%& EINFO & %eVplipEV))".
        iDestruct (NodeInfo_agree_1 with "NIplip NI") as %<-. iClear "NI".
        iDestruct (OmoEinfo_agree with "plip✓eVplip EINFO") as %<-. iClear "EINFO".

        destruct (decide (ninfoplip.(node_key) ≠ ub)) as [CONDub|CONDub]; last first.
        { iDestruct "Link" as (?) "[EINFO [%Hwr %EV]]".
          rewrite Hwr in Hgen'. destruct gen; [|done]. inversion Hgen'.
          iDestruct (OmoEinfo_agree with "plip✓eVplip EINFO") as %<-. iClear "EINFO".
          rewrite EV in eVplipEV. inversion eVplipEV. }

        iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hgen'|].
        iDestruct "H" as (??????) "(EINFO & _ & [%EV _] & _ & plip↪γwm' & NIlip' & _ & _ & _ & [%Le _] & _)".
        iDestruct (OmoEinfo_agree with "plip✓eVplip EINFO") as %<-. iClear "EINFO".
        rewrite EV in eVplipEV. inversion eVplipEV. subst node' tval0. clear eVplipEV.
        iDestruct (ghost_map_elem_agree with "plip↪γwm plip↪γwm'") as %<-. iClear "plip↪γwm'".
        iDestruct (NodeInfo_agree_1 with "NIlip NIlip'") as %<-. iClear "NIlip'".

        iEval (rewrite EV /= view_at_unfold monPred_at_in) in "⊒eVplip@V0'".
        iDestruct "⊒eVplip@V0'" as %LeVmV0'. iPureIntro. solve_lat. }

    iDestruct (ReachableInv_NodeInfo with "Hγr2 NIlip") as %lipNI2.
    iDestruct (big_sepS_delete with "Hnodes2") as "[H Hnodes2]"; [exact lipNI2|].
    iDestruct "H" as (? γls2 El2 omol2 mol2 ninfo2 Mwr2) "(Ml2● & HMwr2 & %VALdomMwr2 & #NIlip' &
      [%EQlocninfolip' %CONDkeyninfolip] & Hγw2 & #RESl2@ninfolip & #Linkl2 & Lastl2)".
    iDestruct (NodeInfo_agree_1 with "NIlip NIlip'") as %<-. iClear "NIlip'".
    rewrite EQlocninfolip in EQlocninfolip'. subst node.
    iDestruct (OmoAuth_Linearizable with "Ml2●") as %OMO_GOODl2.
    iDestruct (OmoSnapOmo_get with "Ml2●") as "#Ml2◯".
    iDestruct (OmoAuth_omo_nonempty with "Ml2●") as %Nomol2.
    have NZomol2 : length omol2 ≠ 0 by destruct omol2.

    (* Collect observation from Guard *)
    iAssert (|={_}=> rcu.(Guard) γrdom γrg g rlV ∗
      ∃ Mnp, SeenEdges lip.(node) Mnp ∗
        if decide (rlV !! ninfolip.(node_aid) = None)
        then emp
        else ∃ n e,
          ⎡mono_list_idx_own ninfolip.(node_γw) n e⎤ ∗
          ⌜ rlV !! ninfolip.(node_aid) = Some n ∧ e ∈ Mnp ⌝)%I
      with "[G]" as ">[G (%& #⊒Mnp & #COND_Mnp)]".
    { iDestruct (view_at_mono_2 _ V1 with "RESl2@ninfolip") as "RESl2@V1"; [solve_lat|].
      iDestruct (view_at_elim with "⊒V1 RESl2@V1") as "(_ & ⊒Mnp0 & _ & _ & BI)".
      destruct (rlV !! ninfolip.(node_aid)) as [n|] eqn:HrlV; last first.
      { iModIntro. iFrame "G". iExists _. iFrame "⊒Mnp0". }

      iDestruct (view_at_intro with "BI") as (Vb) "[_ BI']".
      iMod (rcu.(Guard_seen_linked) with "G BI'") as "[G #>H]"; [solve_ndisj|done|].
      iClear "BI'". clear Vb.
      iDestruct "H" as (???) "(NI & %EQaid & IDX & ⊒e)".
      iDestruct (NodeInfo_agree_2 with "NIlip NI") as %[<- <-]; [done|].
      clear EQaid. iClear "NI".
      iDestruct (SeenEdges_union with "⊒Mnp0 ⊒e") as "⊒Mnp".

      iModIntro. iFrame "G". iExists _. iFrame "⊒Mnp". simpl.
      repeat iExists _. iFrame "IDX". iPureIntro. split; [done|]. set_solver-. }

    (* Access protected resource by Guard to get append_only_loc resource *)
    iDestruct (big_sepL_lookup with "BIG_GBI") as "H"; [exact Hpidx|].
    iDestruct "H" as (?) "(NIlip' & BIlip & GBIlip & _)".
    iDestruct (NodeInfo_agree_1 with "NIlip NIlip'") as %<-. iClear "NIlip'".
    iMod (rcu.(Guard_acc) with "GBIlip G") as "H"; [solve_ndisj|].
    iDestruct "H" as (V1') "[RES RESreturn]".
    iDestruct (view_join_elim' with "RES ⊒V1") as (V1'') "(#⊒V1'' & %LeV1V1'' & RES)".
    iEval (rewrite view_at_later) in "RES".
    iDestruct "RES" as (??) "(>NI & >%EQaid & _ & >omol2↦ & >ro↦ & >dom↦)".
    iEval (rewrite view_at_objective_iff) in "NI".
    iDestruct (NodeInfo_agree_2 with "NIlip NI") as %[<- <-]; [done|]. clear EQaid. iClear "NI".
    rewrite EQlocninfolip.

    iDestruct "⊒Mnp" as (iMnp) "[⊒iMnp COND_iMnp]".
    wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅
      with "[$Ml2● $omol2↦ $⊒iMnp $⊒V1'']"); try done; [solve_ndisj|].
    iIntros (b2 el2 genl2 vl2 Vl2 V2 mol2' omol2' eVl2 eVln2)
      "(Pures & _ & #el2✓eVl2 & #eln2✓eVln2 & Ml2● & #⊒V2 & #⊒iMnp'@V2 & omol2↦ & CASE)".
    iDestruct "Pures" as %(Eqgenl2 & eVl2EV & LeV1''V2).

    iMod ("RESreturn" with "[omol2↦ ro↦ dom↦]") as "G".
    { rewrite view_join_later. iNext.
      iApply (view_join_intro_at with "[omol2↦ ro↦ dom↦] ⊒V2").
      have ? : V1' ⊔ V1'' ⊑ V2 ⊔ V1' by solve_lat.
      have ? : (V1' ⊔ V1'') ⊔ V2 = V2 ⊔ V1' by solve_lat.
      repeat iExists _. iFrame "NIlip HistInv omol2↦ ro↦ dom↦". done. }
    iModIntro.

    iDestruct "CASE" as "[(Pures & _) | [Pures Vw2]]".
    { (* Physical deletion failed, retry *)
      iDestruct "Pures" as %(-> & NEqvl2 & -> & Homol2 & eVln2EV & eVln2SYNC).
      iDestruct (big_sepS_delete_2 with "[Ml2● Hγw2 HMwr2 Lastl2] Hnodes2") as "Hnodes2".
      { repeat iExists _. iFrame "Ml2● NIlip HMwr2 RESl2@ninfolip".
        rewrite Homol2 omo_insert_r_write_op. iFrame "Hγw2 Linkl2 Lastl2".
        iPureIntro. done. }

      (* Close the invariant *)
      iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 Hγni2 Hγag2 HLP2 HkN2 Hnodes2 SND2]") as "_".
      { repeat iExists _. iFrame "Hγg Hγr2 Hγkn2 Hγp2 Hγni2 Hγag2 HLP2 HkN2 Hnodes2 SInv2 SND2".
        iPureIntro. done. }
      iModIntro. wp_if. wp_if.

      wp_apply (wp_delete _ _ _ _ [ #np; #nf; #☠]%V
        with "[lic↦ lic₁↦ lic₂↦ †lic]"); [solve_ndisj|simpl;lia|..].
      { iSplitR "†lic"; [|iLeft; iFrame "†lic"].
        rewrite !own_loc_na_vec_cons !shift_lblock_assoc own_loc_na_vec_nil. iFrame. }
      iIntros "_". wp_seq.
      iApply ("IH1" with "lc↦ lc₁↦ G HΦ"). }

    (* Physical deletion success, proceed to the next iteration *)
    iDestruct "Pures" as %(-> & -> & ->).
    iDestruct "Vw2" as (Vw2 (Eqmol2 & Homol2 & eVln2EV & eVln2SYNC &
      LeVl2V2 & NEqVl2V2 & NLeV2Vl2 & NEqV1V2 & ->)) "_".

    (* Prove that `ninfolip.(node_key) ≠ ub` *)
    destruct (decide (ninfolip.(node_key) = ub)) as [EQninfolipub|NEQninfolipub].
    { iEval (rewrite decide_False; [|lia]) in "Linkl2".
      iDestruct "Linkl2" as (?) "[EINFO [%Hwr %EV]]".
      rewrite omo_write_op_length !Hwr /= in Eqgenl2. inversion Eqgenl2. subst el2. clear Eqgenl2.
      iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
      rewrite eVl2EV in EV. inversion EV. }
    iEval (rewrite decide_True; [|lia]) in "Linkl2".

    iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact Eqgenl2|].
    iDestruct "H" as (???? γn2 ninfo2) "(EINFO & _ & [%EV _] & _ & el2↪γwm & NIγn2 & %EQlocninfon2 &
      ninfo2↦rcu & _ & [%Leninfo2Vl2 %LTkeyninfolipninfo2] & _)".
    iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
    rewrite eVl2EV in EV. inversion EV. subst node' tval Vm. clear EV.
    rename H0 into EQlocninfo2.

    iAssert (rcu.(RcuBlockInfo) γrdom nf ninfo2.(node_aid) (harris_node_rtype γr γni γag lrdom))%I
      with "[-]" as "#BIγn2".
    { iDestruct (ReachableInv_NodeInfo with "Hγr2 NIγn2") as %γn2NI2.
      destruct (decide (γn2 = lip.(node))) as [->|NEQγn2].
      { iDestruct (NodeInfo_agree_1 with "NIlip NIγn2") as %<-. lia. }
      iDestruct (big_sepS_elem_of _ _ γn2 with "Hnodes2") as "H"; [set_solver +γn2NI2 NEQγn2|].
      iDestruct "H" as (???????) "(_ & _ & _ & NI & [%EQloc _] & _ & RES & _)".
      iDestruct (NodeInfo_agree_1 with "NIγn2 NI") as %<-. iClear "NI".
      rewrite -EQlocninfo2 in EQloc. subst node.
      iDestruct "RES" as "(_ & _ & _ & _ & BI)". rewrite -EQlocninfo2.
      iDestruct (view_at_mono_2 _ V2 with "BI") as "BI'"; [solve_lat|].
      iDestruct (view_at_elim with "⊒V2 BI'") as "$". }

    (* To use ABA freedom (node that we've just read is exactly the same node that we've visited during traversal),
       we protect this node and use `GuardedBlockInfo_agree` rule *)
    iAssert (⌜ rlV !! ninfolip.(node_aid) ⊑ Some (length omol2 - 1) ⌝)%I with "[-]" as %HrlVninfolip.
    { destruct (rlV !! ninfolip.(node_aid)) as [n|] eqn:Hn; [|iPureIntro; done].
      iAssert (⌜ n ≤ (length omol2 - 1) ⌝)%I with "[-]" as %LE; [|iPureIntro; done].
      iSimpl in "COND_Mnp". iDestruct "COND_Mnp" as (??) "[IDX [%EQ %eIN]]".
      inversion EQ. subst n0. clear EQ.
      iDestruct (mono_list_auth_idx_lookup with "Hγw2 IDX") as %He.
      apply lookup_lt_Some in He. rewrite -omo_write_op_length in He. iPureIntro. lia. }
    iMod (rcu.(Guard_protect_RcuPointsTo) with "IRD G GBIlip ninfo2↦rcu BIγn2") as "H"; [solve_ndisj|done|].
    iDestruct "H" as "[G #GBIγn2]". rewrite -EQlocninfo2.
    iDestruct (rcu.(GuardedBlockInfo_agree) with "GBIγnf GBIγn2") as %EQ.
    iDestruct (NodeInfo_agree_2 with "NIγnf NIγn2") as %[<- <-]; [done|]. iClear "NIγn2". clear EQ.

    (* Prove that `lip.(node)` is on the latest path *)
    iDestruct "Lastl2" as (????) "(EINFO & [%LAST %EV] & lip↪γp)".
    rewrite last_lookup' -omo_write_op_length Eqgenl2 in LAST. inversion LAST. subst elf. clear LAST.
    iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
    rewrite eVl2EV in EV. inversion EV. subst oloc tval. clear EV. simpl.
    iDestruct (ghost_map_lookup with "Hγp2 lip↪γp") as %lipLPN2.
    apply lookup_gset_to_gmap_Some in lipLPN2 as [lipLPN2%VALLP2 _].
    rewrite elem_of_list_lookup in lipLPN2. destruct lipLPN2 as [idxlip LP2idxlip].

    (* Prove that `γnf` is the immediate successfor of `lip.(node)` in the latest path *)
    iAssert (⌜ LP2 !! (S idxlip) = Some γnf ⌝)%I with "[-]" as %LP2Sidxlip.
    { destruct (le_lt_dec (length LP2) (S idxlip)) as [LE|LT].
      { apply lookup_lt_Some in LP2idxlip as LTidxlip.
        iDestruct "SInv2" as (????) "(_ & _ & NIγt & (_ & %LASTLP2 & _ & %EQninfotub))".
        rewrite last_lookup' (_: length LP2 - 1 = idxlip) in LASTLP2; [|lia].
        rewrite LP2idxlip in LASTLP2. inversion LASTLP2. subst γt. clear LASTLP2.
        iDestruct (NodeInfo_agree_1 with "NIlip NIγt") as %<-. lia. }
      rewrite -lookup_lt_is_Some in LT. destruct LT as [γn LP2Sidxlip].
      iDestruct (big_sepL_lookup with "HLP2") as "H"; [exact LP2idxlip|].
      iDestruct ("H" $! γn with "[]") as "H". { rewrite (_: idxlip + 1 = S idxlip); [|lia]. done. }

      iDestruct "H" as (? ninfon n ???????) "(#NIlip' & #NIγn & [%EQlocninfon %LTkeyninfolipninfon] & EINFO &
        %EV & #el2↪γwm' & _ & Hγw & %LASTesl & _)".
      iDestruct (NodeInfo_agree_1 with "NIlip NIlip'") as %<-. iClear "NIlip'".
      iDestruct (mono_list_auth_own_agree with "Hγw2 Hγw") as %[_ <-].
      rewrite last_lookup' -omo_write_op_length Eqgenl2 in LASTesl. inversion LASTesl. subst elf. clear LASTesl.
      iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
      rewrite eVl2EV in EV. inversion EV. subst n tval Vm. clear EV.
      rename H0 into EQlocninfon.
      iDestruct (ghost_map_elem_agree with "el2↪γwm el2↪γwm'") as %<-. iClear "el2↪γwm'".
      iDestruct (NodeInfo_agree_1 with "NIγnf NIγn") as %<-. iClear "NIγn". iPureIntro. done. }

    (* Prove that `γn1` is the immediate successfor of `γnf` in the latest path *)
    iDestruct (ReachableInv_NodeInfo with "Hγr2 NIγn1") as %γn1NI2.
    iAssert (⌜ LP2 !! (S (S idxlip)) = Some γn1 ⌝)%I with "[-]" as %LP2SSidxip.
    { destruct (le_lt_dec (length LP2) (S (S idxlip))) as [LE|LT].
      { apply lookup_lt_Some in LP2Sidxlip as LTSidxlip.
        iDestruct "SInv2" as (????) "(_ & _ & NIγt & (_ & %LASTLP2 & _ & %EQninfotub))".
        rewrite last_lookup' (_: length LP2 - 1 = S idxlip) in LASTLP2; [|lia].
        rewrite LP2Sidxlip in LASTLP2. inversion LASTLP2. subst γt. clear LASTLP2.
        iDestruct (NodeInfo_agree_1 with "NIγnf NIγt") as %<-. lia. }
      rewrite -lookup_lt_is_Some in LT. destruct LT as [γn LP2SSidxlip].
      iDestruct (big_sepL_lookup with "HLP2") as "H"; [exact LP2Sidxlip|].
      iDestruct ("H" $! γn with "[]") as "H";
        [rewrite (_: S (S idxlip) = S idxlip + 1) in LP2SSidxlip; [done|lia]|].

      iDestruct "H" as (? ninfon n ???????) "(#NIγnf' & #NIγn & [%EQlocninfon %LTkeyninfofninfon] & elf✓eVlf &
        %eVlfEV & #elf↪γwm & _ & Hγw & %LASTesl & _)".
      iDestruct (NodeInfo_agree_1 with "NIγnf NIγnf'") as %<-. iClear "NIγnf'".

      iDestruct (ReachableInv_NodeInfo with "Hγr2 NIγnf") as %γnfNI2.
      destruct (decide (γnf = lip.(node))) as [->|NEQγnf].
      { iDestruct (NodeInfo_agree_1 with "NIlip NIγnf") as %<-. lia. }
      iDestruct (big_sepS_elem_of _ _ γnf with "Hnodes2") as "H"; [set_solver +γnfNI2 NEQγnf|].
      iDestruct "H" as (???????) "(_ & _ & _ & NI & [%EQloc _] & Hγw' & _ & #Link & _)".
      iDestruct (NodeInfo_agree_1 with "NIγnf NI") as %<-. iClear "NI".
      rewrite EQlocninfof in EQloc. subst node.
      iDestruct (mono_list_auth_own_agree with "Hγw Hγw'") as %[_ ->].

      (* Use the fact that logically deleted edge is still the latest edge *)
      iDestruct (mono_list_idx_own_get with "Hγw1◯") as "IDX"; [exact Eqgenl1|].
      iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Eqgenl1'.
      iDestruct (logical_deletion_last_message with "Hγw Link el1✓eVl1") as %LASTesl'.
      { rewrite elem_of_list_lookup. by eexists. } { rewrite eVl1EV. done. } { done. }
      rewrite LASTesl in LASTesl'. inversion LASTesl'. subst elf. clear LASTesl'.
      iDestruct (ghost_map_elem_agree with "el1↪γwm elf↪γwm") as %<-. iClear "elf↪γwm".
      iPureIntro. done. }

    (* Update an invariant for the latest path *)
    iDestruct (OmoLt_get_append_w _ _ _ _ _ _ (length El2) with "[Ml2●] el2✓eVl2") as "#el2<eln2".
    { rewrite -lookup_omo_wr_event in Eqgenl2. eapply lookup_omo_event_valid in Eqgenl2; [|done].
      unfold not. intros. subst el2. rewrite lookup_lt_is_Some in Eqgenl2. lia. }
    { rewrite Homol2. iFrame. }
    iPoseProof "NIlip" as "(_ & _ & Tnp)".
    iDestruct (ShadowedBy_overwrite with "Tnp el2<eln2") as "#el2←eln2".
    iMod (ghost_map_insert_persist (length El2) γn1 with "HMwr2") as "[HMwr2 #eln2↪γwm]".
    { rewrite -not_elem_of_dom. unfold not. intros IN. rewrite VALdomMwr2 in IN.
      rewrite elem_of_list_lookup in IN. destruct IN as [i Hi].
      rewrite -lookup_omo_wr_event in Hi.
      eapply lookup_omo_event_valid in Hi as H; [|done].
      rewrite lookup_lt_is_Some in H. lia. }

    iMod (physical_deletion_LP_update with "⊒V2 IRD HkN2 HLP2 SInv2 Hnodes2 Hγr2 Hγp2 Hγkn2 LPBI2 [] NIlip Hγw2
      Linkl2 eln2↪γwm el2←eln2 el2✓eVl2 eln2✓eVln2 el2<eln2 [] NIγn1") as (LPN2') "(HkN2 & HLP2' & BIG_Perm &
      #SInv2' & Hnodes2 & Hγr2 & Hγp2 & Hγkn2 & Hγw2 & #ninfolip↦rcu & #eln2↦ₗγnf & #ICEkeyv2 & #BIG_ICE & [%VALLP2' %SubLPN2'LPN2])".
    { done. } { done. } { done. } { solve_ndisj. } { done. } { done. } { done. } { apply lookup_lt_Some in Hpidx. lia. }
    { rewrite last_lookup' -omo_write_op_length. done. } { eexists. rewrite eVl2EV. done. } { rewrite eVln2EV. done. }
    { solve_lat. } { solve_lat. } { done. } { lia. }
    { rewrite (_: drop (S idxlip) (take (S (S idxlip)) LP2) = [γnf]); last first.
      { erewrite drop_S; last first.
        { rewrite lookup_take_Some. split; [done|]. lia. }
        rewrite drop_ge; [done|]. rewrite take_length. lia. }
      iApply big_sepL_singleton.
      iDestruct (mono_list_lb_own_le (take (S genl1) (omo_write_op omol1)) with "Hγw1◯") as "Hγw1◯'".
      { apply prefix_take. }
      repeat iExists _. iFrame "NIγnf Hγw1◯' el1✓eVl1". iPureIntro.
      erewrite take_S_r; [|done]. rewrite last_snoc eVl1EV. split_and!; try done.
      clear -LeV0'''Vl1V1 LeV1V1'' LeV1''V2. solve_lat. }
    { iExists _. iFrame "⊒iMnp'@V2". iApply view_at_objective_iff.
      iApply big_sepS_singleton. iExists (length El2). iSplitL; [|iPureIntro; set_solver-].
      iApply (OmoEq_get_from_Einfo with "eln2✓eVln2"). }

    (* Close the invariant *)
    iDestruct (big_sepS_delete_2 with "[Ml2● HMwr2 Hγw2 lip↪γp] Hnodes2") as "Hnodes2".
    { iDestruct (mono_list_lb_own_get with "Hγw2") as "#Hγw2◯".
      repeat iExists _. iFrame "Ml2● NIlip RESl2@ninfolip HMwr2".
      rewrite Homol2 omo_append_w_write_op. iFrame "Hγw2". iSplitR; last iSplitR; last iSplitR.
      - iPureIntro. intros e. rewrite dom_insert_L elem_of_union elem_of_singleton.
        rewrite elem_of_app elem_of_list_singleton. split.
        + intros [-> | eIN]; [by right|]. left. rewrite VALdomMwr2 in eIN. done.
        + intros [eIN | ->]; [|by left]. right. rewrite -VALdomMwr2 in eIN. done.
      - iPureIntro. split_and!; try done.
      - rewrite (@decide_True _ (ninfolip.(node_key) ≠ ub)); [|lia]. iApply big_sepL_snoc. iFrame "Linkl2".
        repeat iExists _. iFrame "eln2✓eVln2 NIγn1 eln2↪γwm eln2↦ₗγnf BIG_ICE ninfolip↦rcu".
        iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL.
        + iApply (OmoEview_mono_obj with "⊒iMnp'@V2"); set_solver-.
        + iPureIntro. rewrite eVln2EV. split; [done|]. by left.
        + rewrite -omo_write_op_length (_: length omol2 = S (length omol2 - 1)); [|lia].
          iDestruct (mono_list_idx_own_get (length omol2 - 1) with "Hγw2◯") as "IDX".
          { rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in Eqgenl2. }
          repeat iExists _. iFrame "IDX el2✓eVl2". iPureIntro. rewrite eVl2EV. done.
        + iPureIntro. done.
        + iSplitL.
          { clear -Leninfo1Vl1 LeV0'''Vl1V1 LeV1V1'' LeV1''V2.
            iPureIntro. solve_lat. }
          apply lookup_lt_Some in Hpidx as LTpidx.
          destruct (decide (pidx = length p - 1)) as [->|NEQpidx].
          * rewrite -last_lookup' LASTp in Hpidx. inversion Hpidx. subst lip. clear Hpidx.
            iDestruct (NodeInfo_agree_1 with "NIlif NIlip") as %<-. iClear "NIlip".
            iPureIntro. lia.
          * iDestruct ("INCkey" $! pidx (length p - 1) with "[]") as "H".
            { iPureIntro. rewrite last_lookup' in LASTp. split_and!; try done. lia. }
            iDestruct "H" as (??) "(NIlip' & NIlif' & %LTkeyninfolipninfolif)".
            iDestruct (NodeInfo_agree_1 with "NIlip NIlip'") as %<-. iClear "NIlip'".
            iDestruct (NodeInfo_agree_1 with "NIlif NIlif'") as %<-. iClear "NIlif'".
            iPureIntro. lia.
        + destruct (decide (ninfolip.(node_key) = lb)) as [CONDlb|CONDlb]; [done|]. simpl.
          iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact Eqgenl2|].
          iDestruct "H" as (??????) "(EINFO & _ & [%EV _] & _ & _ & _ & _ & _ & _ & _ & CASE & _)".
          iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-.
          rewrite eVl2EV in EV. inversion EV. subst node' tval Vm. clear EV.
          iEval (rewrite decide_False; [|lia]) in "CASE". iDestruct "CASE" as (?) "[ICE %LeVVl2]".
          iDestruct "ICEkeyv2" as (?) "ICEkeyv2".
          iDestruct (IsCE_agree with "ICEkeyv2 ICE") as %->.
          repeat iExists _. iFrame "ICEkeyv2". iPureIntro. solve_lat.
      - repeat iExists _. iFrame "eln2✓eVln2". rewrite last_snoc eVln2EV.
        iSplit; [done|]. iFrame "lip↪γp". }

    iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 Hγni2 Hγag2 HLP2' HkN2 Hnodes2 SND2]") as "_".
    { repeat iExists _. iFrame "Hγg Hγr2 Hγkn2 Hγp2 Hγni2 Hγag2 HLP2' HkN2 Hnodes2 SInv2' SND2".
      iPureIntro. split_and!; try done. set_solver +SubLPN2NG2 SubLPN2'LPN2. }

    (* Retire this node we've just detached *)
    iModIntro. wp_if.
    rewrite (_: drop (S idxlip) (take (S (S idxlip)) LP2) = [γnf]); last first.
    { erewrite drop_S; last first.
      { rewrite lookup_take_Some. split; [done|]. lia. }
      rewrite drop_ge; [done|]. rewrite take_length. lia. }
    iEval (rewrite big_sepL_singleton) in "BIG_Perm".
    iDestruct "BIG_Perm" as (?) "[NI Perm]".
    iDestruct (NodeInfo_agree_1 with "NIγnf NI") as %<-. iClear "NI".
    wp_apply (rcu.(rcu_domain_retire_spec) with "IRD BIγnf [$Perm]"); [done|].

    iIntros "_". wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.

    (* Prepare loop invariant for next iteration *)
    set p' := p ++ [Link γnf el1].
    iAssert (HMLoopInv γr γni γag γk γko γrg γrdom lrdom p' M lic keyv)%I with "[lic↦ lic₁↦]" as "LInv".
    { iExists _,_,_,pidx. iFrame.
      iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL;
      last iSplitL; last iSplitL; last iSplitL; last iSplitL.
      - iApply (PathConsistency_snoc with "PATH✓ []"); [done|]. iFrame "lif↦ₗγnf".
      - iApply big_sepL_snoc. iFrame "T✓".
        repeat iExists _. iFrame "M⊢Mnf UBl1'".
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
      - iDestruct "LTkeyv" as (??) "[NIlip' [%Hpidx' %LT]]".
        rewrite Hpidx in Hpidx'. inversion Hpidx'. subst lip0. clear Hpidx'.
        iDestruct (NodeInfo_agree_1 with "NIlip NIlip'") as %<-. iClear "NIlip'".
        repeat iExists _. iFrame "NIlip". iPureIntro. split; [|done].
        rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in Hpidx.
      - iExists lip,(Link γnf el1),_,_,_,_,_. iFrame "NIlip lip✓eVlip el1✓eVl1".
        iPureIntro. rewrite last_snoc eVlipEV eVl1EV. split_and!; try done.
        rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in Hpidx.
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
        repeat iExists _. iFrame "el1✓eVl1". iSplitL; last iSplitL.
        + repeat iExists _. iFrame "NIγnf Hγw1◯". iPureIntro.
          rewrite elem_of_list_lookup. by eexists.
        + iDestruct (view_at_elim with "⊒V1 ⊒iMnf'@V1") as "Seen".
          iExists _. iFrame "Seen". iApply big_sepS_singleton.
          iExists _. iFrame "el1=eln1". iPureIntro. set_solver-.
        + iApply monPred_in_mono; [|iFrame "⊒V1"]. simpl.
          rewrite eVl1EV /=. solve_lat.
      - iApply big_sepL_snoc. iFrame "BIG_GBI".
        repeat iExists _. iFrame "NIγnf". rewrite EQlocninfof. iFrame "BIγnf GBIγnf".
        repeat iExists _. iFrame "el1↪γwm NIγn1". rewrite EQlocninfo1. iFrame "BIγn1 GBIγn1".
      - rewrite drop_app_le; [|by apply lookup_lt_Some in Hpidx; lia].
        iApply big_sepL_snoc. iFrame "BIG_marked".
        repeat iExists _. iFrame "el1✓eVl1". iPureIntro. rewrite eVl1EV. done. }

    iDestruct (view_at_intro_incl with "LInv ⊒V2") as (V2') "(#⊒V2' & %LeV2V2' & LInv@V2')".
    iDestruct (view_at_mono_2 _ V2' with "SeenKey@V0'") as "SeenKey@V2'".
    { clear -LeV0'V0''' LeV0'''Vl1V1 LeV1V1'' LeV1''V2 LeV2V2'. solve_lat. }
    iApply ("IH2" $! p' V2' with "[] lc↦ lc₁↦ G HΦ †lic lic₂↦ LInv@V2' ⊒V2' SeenKey@V2'").
    iPureIntro. clear -LeV0V0' LeV0'V0''' LeV0'''Vl1V1 LeV1V1'' LeV1''V2 LeV2V2'. solve_lat. }

  simpl. wp_pure _ credit:"£". wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (! _)%E.

  (* Non-atomically read the key value *)
  iMod (rcu.(Guard_acc) with "GBIγnf G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V1') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V1") as (V1'') "(#⊒V1'' & %LeV1V1'' & RES)".
  iEval (rewrite view_at_later) in "RES".
  iDestruct "RES" as (??) "(>NI & >%EQaid & _ & >omo↦ & >γnf_ro↦ & >γnf_dom↦)".
  iEval (rewrite view_at_objective_iff) in "NI".
  iDestruct (NodeInfo_agree_2 with "NIγnf NI") as %[<- <-]; [done|]. clear EQaid. iClear "NI".

  iDestruct (view_at_mono_2 _ V1 with "⊒γnf_ro@ninfof") as "⊒γnf_ro@V1"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V1 ⊒γnf_ro@V1") as "⊒γnf_ro".
  wp_apply (ROSeen_read_non_atomic with "[$⊒γnf_ro $γnf_ro↦ $⊒V1'']"); [solve_ndisj|].
  iIntros (V1''') "([_ %LeV1''V1'''] & #⊒V1''' & γnf_ro↦)".

  iMod ("RESreturn" with "[omo↦ γnf_ro↦ γnf_dom↦]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omo↦ γnf_ro↦ γnf_dom↦] ⊒V1'''").
    have ? : V1' ⊔ V1'' ⊑ V1''' ⊔ V1' by solve_lat.
    have ? : (V1' ⊔ V1'') ⊔ V1''' = V1''' ⊔ V1' by solve_lat.
    repeat iExists _. iFrame "NIγnf HistInv omo↦ γnf_ro↦ γnf_dom↦". done. }
  iModIntro. wp_pures.
  have [LTninfofkeyv|LEkeyvninfof] : (ninfof.(node_key) < keyv ∨ keyv ≤ ninfof.(node_key))%Z by lia.
  { (* No tag, node value is less than our goal. Proceed to next iteration *)
    iDestruct "CASE" as "[[[_ %LE] _]|[%NEQninfofub [_|%Contra]]]"; try lia.
    rewrite bool_decide_true; [|done].
    wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write. wp_pures.
    rewrite !shift_0. wp_bind (_ <- _)%E.

    (* Inv access 2: protect the next node *)
    Local Opaque HarrisInternalInv.
    iInv "HInv" as "H" "Hclose".
    Local Transparent HarrisInternalInv.
    iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
    iDestruct "H" as (γkn2 γr2 γp2 γni2 γag2 lb2 ub2 γrdom2 lrdom2 kN2 LP2 LPN2 NI2 Mag2) "(Hγg' & Hγr2 &
      Hγkn2 & Hγp2 & Hγni2 & Hγag2 & HkN2 & Hnodes2 & HLP2 & #SInv2 & SND2 & (%VALdom2 & %VALLP2 & %SubLPN2NG2))".
    iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
    destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".

    iEval (rewrite decide_True; [|lia]) in "Linkl1".
    iDestruct (big_sepL_lookup with "Linkl1") as "H"; [exact Eqgenl1|].
    iDestruct "H" as (? n1 ?? γn1 ninfo1) "(EINFO & ⊒el1@Vl1 & [%EV _] & _ & el1↪γwm & NIγn1 & %EQlocninfo1 &
      ninfof↦rcu & el1↦ₗγn1 & [%Leninfo1Vl1 %LTninfofninfo1] & _)".
    iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
    rewrite eVl1EV in EV. inversion EV. subst oloc tval Vm. clear EV.

    iAssert (rcu.(RcuBlockInfo) γrdom n1 ninfo1.(node_aid) (harris_node_rtype γr γni γag lrdom))%I
      with "[-]" as "#BIγn1".
    { iDestruct (ReachableInv_NodeInfo with "Hγr2 NIγn1") as %γn1NI2.
      iDestruct (big_sepS_elem_of with "Hnodes2") as "H"; [exact γn1NI2|].
      iDestruct "H" as (???????) "(_ & _ & _ & NI & [%EQloc _] & _ & RES & _)".
      iDestruct (NodeInfo_agree_1 with "NIγn1 NI") as %<-. iClear "NI".
      rewrite EQlocninfo1 in EQloc. subst node.
      iDestruct "RES" as "(_ & _ & _ & _ & BI)".
      iDestruct (view_at_mono_2 _ V1 with "BI") as "BI'"; [solve_lat|].
      iDestruct (view_at_elim with "⊒V1 BI'") as "BI''".
      iEval (rewrite EQlocninfo1) in "BI''". iFrame "BI''". }

    iMod (rcu.(Guard_protect_RcuPointsTo) with "IRD G GBIγnf ninfof↦rcu BIγn1") as "H"; [solve_ndisj|done|].
    iDestruct "H" as "[G #GBIγn1]".
    wp_write.

    (* Close the invariant *)
    iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 Hγni2 Hγag2 HLP2 HkN2 Hnodes2 SND2]") as "_".
    { repeat iExists _. iFrame "Hγg Hγr2 Hγkn2 Hγp2 Hγni2 Hγag2 HLP2 HkN2 Hnodes2 SInv2 SND2".
      iPureIntro. done. }
    iModIntro. wp_seq.

    set p' := p ++ [Link γnf el1].
    iAssert (HMLoopInv γr γni γag γk γko γrg γrdom lrdom p' M lic keyv)%I with "[lic↦ lic₁↦]" as "LInv".
    { iExists _,_,_,(length p). iFrame.
      iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL;
      last iSplitL; last iSplitL; last iSplitL; last iSplitL.
      - iApply (PathConsistency_snoc with "PATH✓ []"); [done|]. iFrame "lif↦ₗγnf".
      - iApply big_sepL_snoc. iFrame "T✓".
        repeat iExists _. iFrame "M⊢Mnf UBl1'".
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
      - iExists (Link γnf el1),_. iFrame "NIγnf". iPureIntro.
        rewrite lookup_app_1_eq. split; [done|]. lia.
      - iExists (Link γnf el1),(Link γnf el1),_,_,_,_,_. iFrame "NIγnf el1✓eVl1".
        iPureIntro. rewrite lookup_app_1_eq last_snoc eVl1EV. split_and!; try done.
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
        repeat iExists _. iFrame "el1✓eVl1". iSplitL; last iSplitL.
        + repeat iExists _. iFrame "NIγnf Hγw1◯". iPureIntro.
          rewrite elem_of_list_lookup. by eexists.
        + iDestruct (view_at_elim with "⊒V1 ⊒iMnf'@V1") as "Seen".
          iExists _. iFrame "Seen". iApply big_sepS_singleton.
          iExists _. iFrame "el1=eln1". iPureIntro. set_solver-.
        + iApply monPred_in_mono; [|iFrame "⊒V1"]. simpl.
          rewrite eVl1EV /=. solve_lat.
      - iApply big_sepL_snoc. iFrame "BIG_GBI".
        repeat iExists _. iFrame "NIγnf". rewrite EQlocninfof. iFrame "BIγnf GBIγnf".
        repeat iExists _. iFrame "el1↪γwm NIγn1". rewrite EQlocninfo1. iFrame "BIγn1 GBIγn1".
      - iClear "#". rewrite drop_ge; [done|]. rewrite app_length /=. lia. }

    iDestruct (view_at_intro_incl with "LInv ⊒V1'''") as (V2) "(#⊒V2 & %LeV1'''V2 & LInv@V2)".
    iDestruct (view_at_mono_2 _ V2 with "SeenKey@V0'") as "SeenKey@V2"; [solve_lat|].
    iApply ("IH2" $! p' V2 with "[] lc↦ lc₁↦ G HΦ †lic lic₂↦ LInv@V2 ⊒V2 SeenKey@V2").
    iPureIntro. solve_lat. }

  (* No tag, node value is not less than our goal. Stop iteration here. *)
  iDestruct "CASE" as "[[_ Post]|[_ [[_ %Contra]|%Contra]]]"; try lia. iClear "IH1 IH2".
  rewrite (bool_decide_false (ninfof.(node_key) < keyv)%Z); [|lia].
  wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_write.
  wp_pures. rewrite !shift_0. wp_read. wp_write.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_write.
  wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_read. wp_let.

  wp_apply (wp_delete _ _ _ _ [ #np; #nf; #(bool_decide (ninfof.(node_key) = keyv))]%V
    with "[lic↦ lic₁↦ lic₂↦ †lic]"); [solve_ndisj|simpl;lia|..].
  { iSplitR "†lic"; [|iLeft; iFrame "†lic"].
    rewrite !own_loc_na_vec_cons !shift_lblock_assoc own_loc_na_vec_nil. iFrame. }
  iIntros "_". wp_pures.

  iDestruct "Post" as (??????????) "(H1 & H2 & H3 & H4 & H5 & H6 & % & CASE)".
  iApply "HΦ". simpl. iFrame "⊒V1 lc↦ lc₁↦ H1 H2 H3 H4 H5 H6 G SeenKey@V0'". iSplit.
  { iPureIntro.
    rewrite (_: bool_decide (ninfof.(node_key) = keyv)
                = bool_decide (keyv = ninfof.(node_key))); last first.
    { destruct (decide (ninfof.(node_key) = keyv)) as [->|NEQ]; [done|].
      rewrite !bool_decide_false; [|done..]. done. }
    des. split_and!; try done. clear -LeV0V0' LeV0'V0''' LeV0'''Vl1V1. solve_lat. }
  destruct (decide (keyv = ninfof.(node_key))).
  - do 2 (rewrite bool_decide_true; [|done]). iFrame "CASE".
  - do 2 (rewrite bool_decide_false; [|done]). iFrame "CASE".
Qed.

End Harris_michael_find.
