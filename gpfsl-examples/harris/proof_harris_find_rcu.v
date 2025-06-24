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

Section Harris_find.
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

Definition HLoopInv γr γni γag γk γko γrg γrdom lrdom p M lic keyv : vProp :=
  ∃ np nf np_next pidx,
    HLoopInvInternal rcuN rcu p pidx γr γni γag γk γko M keyv γrg γrdom lrdom np np_next nf ∗
    lic ↦ #np ∗ (lic >> 1) ↦ #nf ∗ (lic >> 2) ↦ #np_next.

Lemma harris_find_spec :
  harris_find_spec_strong' N rcuN rcu (harris_find rcu).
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
  iDestruct "lic↦" as "(lic↦ & lic₁↦ & lic₂↦ & lic₃↦ & _)".
  wp_read. wp_write. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_write.
  wp_pures. rewrite -[Z.to_nat 2]/(2%nat) -[Z.to_nat 1]/(1%nat). wp_read. wp_write.

  iAssert (∃ p, HLoopInv γr γni γag γk γko γrg γrdom lrdom p M lic keyv)%I
    with "[lic↦ lic₁↦ lic₂↦]" as (p) "LInv".
  { iExists [li_init]. repeat iExists _. iFrame "LInvInnerInit". iFrame. }
  iCombine "LInv SeenKey" as "RES".
  Local Opaque SeenKey.
  iDestruct (view_at_intro_incl with "RES ⊒V0") as (V0') "(#⊒V0' & %LeV0V0' & [LInv@V0' #SeenKey@V0'])".
  Local Transparent SeenKey.

  iLöb as "IH2" forall (p V0' LeV0V0') "⊒V0' SeenKey@V0'".
  iDestruct "LInv@V0'" as (????) "(#LInvInt@V0' & lic↦ & lic₁↦ & lic₂↦)".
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
  iDestruct (view_at_elim with "⊒V0' lic₂↦") as "lic₂↦".

  iModIntro. wp_pures. destruct (decide (tval = 0%Z)) as [->|NEQtval0]; last first.
  { (* Read tagged pointer. Go into loop *)
    iDestruct "CASE" as "[[[-> _] _]|[%NEQninfofub [[-> %LTninfofkeyv]|->]]]"; [done..|].
    rewrite bool_decide_false; [|done]. wp_pure _ credit:"£". wp_pures.
    rewrite -[Z.to_nat 1]/(1%nat). wp_bind (_ <- _)%E.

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
    iAssert (HLoopInv γr γni γag γk γko γrg γrdom lrdom p' M lic keyv)%I with "[lic↦ lic₁↦ lic₂↦]" as "LInv".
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

    iDestruct (view_at_intro_incl with "LInv ⊒V1") as (V1') "(#⊒V1' & %LeV1V1' & LInv@V1')".
    iDestruct (view_at_mono_2 _ V1' with "SeenKey@V0'") as "SeenKey@V1'"; [solve_lat|].
    iApply ("IH2" $! p' V1' with "[] lc↦ lc₁↦ G HΦ †lic lic₃↦ LInv@V1' ⊒V1' SeenKey@V1'").
    iPureIntro. solve_lat. }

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
  { (* Current node has smaller key than the key in question. Thus, go into next loop *)
    iDestruct "CASE" as "[[[_ %LE] _]|[%NEQninfofub [_|%Contra]]]"; try lia.
    rewrite bool_decide_true; [|done].
    wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write. wp_pures. rewrite !shift_0. wp_write.
    wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_bind (_ <- _)%E.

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
    iAssert (HLoopInv γr γni γag γk γko γrg γrdom lrdom p' M lic keyv)%I with "[lic↦ lic₁↦ lic₂↦]" as "LInv".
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
    iApply ("IH2" $! p' V2 with "[] lc↦ lc₁↦ G HΦ †lic lic₃↦ LInv@V2 ⊒V2 SeenKey@V2").
    iPureIntro. solve_lat. }

  (* Now we're done. Stop traversing *)
  rewrite (bool_decide_false (ninfof.(node_key) < keyv)%Z); [|lia].
  wp_pures. rewrite -[Z.to_nat 3]/(3%nat). wp_write.
  wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_read.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_pures.

  destruct (decide (np_next = nf)) as [->|NEQnp_nextnf].
  { (* Skip physical deletion *)
    rewrite (bool_decide_true (loc_to_tagged_loc nf = loc_to_tagged_loc nf)); [|done].
    iDestruct "CASE" as "[[_ Post]|[_ [[_ %Contra]|%Contra]]]"; try lia.

    wp_pures. rewrite !shift_0. wp_read. wp_write.
    wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_write.
    wp_pures. rewrite -[Z.to_nat 3]/(3%nat). wp_read. wp_let.

    wp_apply (wp_delete _ _ _ _ [ #np; #nf; #nf; #(bool_decide (ninfof.(node_key) = keyv))]%V
      with "[lic↦ lic₁↦ lic₂↦ lic₃↦ †lic]"); [solve_ndisj|simpl;lia|..].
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
    - do 2 (rewrite bool_decide_false; [|done]). iFrame "CASE". }

  (* Perform physical deletion *)
  rewrite (bool_decide_false (loc_to_tagged_loc np_next = loc_to_tagged_loc nf)); last first.
  { unfold not. intros. destruct np_next, nf. inversion H. subst b0 z0. done. }
  wp_pures. rewrite shift_0. wp_read. wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_read.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_bind (casʳᵃ(_,_,_))%E.
  iDestruct "CASE" as "[[_ Post]|[_ [[_ %Contra]|%Contra]]]"; try lia. iClear "IH2".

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
  iDestruct "H" as (V1'''') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V1'''") as (V1''''') "(#⊒V1''''' & %LeV1'''V1''''' & RES)".
  iEval (rewrite view_at_later) in "RES".
  iDestruct "RES" as (??) "(>NI & >%EQaid & _ & >omol2↦ & >ro↦ & >dom↦)".
  iEval (rewrite view_at_objective_iff) in "NI".
  iDestruct (NodeInfo_agree_2 with "NIlip NI") as %[<- <-]; [done|]. clear EQaid. iClear "NI".
  rewrite EQlocninfolip.

  iDestruct "⊒Mnp" as (iMnp) "[⊒iMnp COND_iMnp]".
  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅
    with "[$Ml2● $omol2↦ $⊒iMnp $⊒V1''''']"); try done; [solve_ndisj|].
  iIntros (b2 el2 genl2 vl2 Vl2 V2 mol2' omol2' eVl2 eVln2)
    "(Pures & _ & #el2✓eVl2 & #eln2✓eVln2 & Ml2● & #⊒V2 & #⊒iMnp'@V2 & omol2↦ & CASE)".
  iDestruct "Pures" as %(Eqgenl2 & eVl2EV & LeV1'''''V2).

  iMod ("RESreturn" with "[omol2↦ ro↦ dom↦]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omol2↦ ro↦ dom↦] ⊒V2").
    have ? : V1'''' ⊔ V1''''' ⊑ V2 ⊔ V1'''' by solve_lat.
    have ? : (V1'''' ⊔ V1''''') ⊔ V2 = V2 ⊔ V1'''' by solve_lat.
    repeat iExists _. iFrame "NIlip HistInv omol2↦ ro↦ dom↦". done. }
  iModIntro.

  iDestruct "CASE" as "[(Pures & _) | [Pures Vw2]]".
  { (* CAS failed, retry find operation *)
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

    wp_apply (wp_delete _ _ _ _ [ #np; #nf; #np_next; #(bool_decide (ninfof.(node_key) = keyv))]%V
      with "[lic↦ lic₁↦ lic₂↦ lic₃↦ †lic]"); [solve_ndisj|simpl;lia|..].
    { iSplitR "†lic"; [|iLeft; iFrame "†lic"].
      rewrite !own_loc_na_vec_cons !shift_lblock_assoc own_loc_na_vec_nil. iFrame. }
    iIntros "_". wp_seq.
    iApply ("IH1" with "lc↦ lc₁↦ G HΦ"). }

  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "Vw2" as (Vw2 (Eqmol2 & Homol2 & eVln2EV & eVln2SYNC & LeVl2V2 &
    NEqVl2V2 & NLeV2Vl2 & NEqV1'''''V2 & ->)) "_".

  destruct (decide (ninfolip.(node_key) = ub)) as [EQninfolipub|NEQninfolipub].
  { iEval (rewrite decide_False; [|lia]) in "Linkl2".
    iDestruct "Linkl2" as (?) "[EINFO [%Hwr %EV]]".
    rewrite omo_write_op_length Hwr /= in Eqgenl2. inversion Eqgenl2. subst el2.
    iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-.
    rewrite eVl2EV in EV. inversion EV. }
  iEval (rewrite decide_True; [|lia]) in "Linkl2".

  iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact Eqgenl2|].
  iDestruct "H" as (???? γn2 ninfo2) "(EINFO & _ & [%EV _] & _ & el2↪γwm & NIγn2 & %EQlocninfon2 &
    ninfo2↦rcu & _ & [%Leninfo2Vl2 %LTkeyninfolipninfo2] & _)".
  iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
  rewrite eVl2EV in EV. inversion EV. subst node' tval Vm. clear EV.
  rename H0 into EQlocninfo2.

  iAssert (rcu.(RcuBlockInfo) γrdom np_next ninfo2.(node_aid) (harris_node_rtype γr γni γag lrdom))%I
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
     we protect this node and will later use `GuardedBlockInfo_agree` rule *)
  iAssert (⌜ rlV !! ninfolip.(node_aid) ⊑ Some (length omol2 - 1) ⌝)%I with "[-]" as %HrlVninfolip.
  { destruct (rlV !! ninfolip.(node_aid)) as [n|] eqn:Hn; [|iPureIntro; done].
    iAssert (⌜ n ≤ (length omol2 - 1) ⌝)%I with "[-]" as %LE; [|iPureIntro; done].
    iSimpl in "COND_Mnp". iDestruct "COND_Mnp" as (??) "[IDX [%EQ %eIN]]".
    inversion EQ. subst n0. clear EQ.
    iDestruct (mono_list_auth_idx_lookup with "Hγw2 IDX") as %He.
    apply lookup_lt_Some in He. rewrite -omo_write_op_length in He. iPureIntro. lia. }
  iMod (rcu.(Guard_protect_RcuPointsTo) with "IRD G GBIlip ninfo2↦rcu BIγn2") as "H"; [solve_ndisj|done|].
  iDestruct "H" as "[G #GBIγn2]".

  (* Prove that `lip.(node)` is in the latest path `LP2` *)
  iDestruct "Lastl2" as (elf2 ???) "(#elf2✓eVlf2 & [%LASTelf2 %eVlf2EV] & lip↪γp)".
  rewrite last_lookup' -omo_write_op_length Eqgenl2 in LASTelf2.
  inversion LASTelf2. subst elf2. clear LASTelf2.
  iDestruct (OmoEinfo_agree with "el2✓eVl2 elf2✓eVlf2") as %<-. iClear "elf2✓eVlf2".
  rewrite eVl2EV in eVlf2EV. inversion eVlf2EV. subst oloc0 tval. clear eVlf2EV. simpl.
  iDestruct (ghost_map_lookup with "Hγp2 lip↪γp") as %lipLPN2.
  apply lookup_gset_to_gmap_Some in lipLPN2 as [lipLP2%VALLP2 _].
  apply elem_of_list_lookup in lipLP2 as [idxlip LP2idxlip].

  (* Prove that all later nodes in traversed path are also in `LP2` *)
  iAssert (⌜ drop (S pidx) (node <$> p) = drop (S idxlip) (take (idxlip + length p - pidx) LP2) ⌝)%I
    with "[Hnodes2 HLP2 Hγw2 Hγr2 Ml2●]" as %EQpLP2.
  { clear LASTp. iClear "LInvInt@V0' PATH✓ T✓ LTkeyv INITp". clear lic.
    iInduction p as [|lic p] "IH" using rev_ind; [done|].

    apply lookup_lt_Some in Hpidx as LTpidx. rewrite app_length /= in LTpidx.
    destruct (decide (pidx = length p)) as [->|NEQpidx].
    { iPureIntro. rewrite drop_ge; [|by rewrite fmap_length app_length /=; lia].
      rewrite drop_ge; [done|]. rewrite take_length app_length /=.
      rewrite (_: idxlip + (length p + 1) - length p = S idxlip); [|lia]. lia. }
    rewrite lookup_app_l in Hpidx; [|lia].

    iDestruct ("IH" with "[] [] [] [] [] [] Hnodes2 HLP2 Hγw2 Hγr2 Ml2●") as %EQpLP2; [done|..].
    { iModIntro. iIntros (i j li lj) "(%Hli & %Hlj & %LTij)".
      iApply ("INCkey" $! i j). iPureIntro.
      apply lookup_lt_Some in Hlj as LTj. rewrite !lookup_app_l; [|lia..].
      split_and!; try done. }
    { iModIntro. iIntros (i li li') "[%Hi %HSi]".
      apply lookup_lt_Some in HSi as LTSi.
      iApply ("CONp" $! i). iPureIntro. rewrite !lookup_app_l; [|lia..]. done. }
    { iModIntro. iApply (view_at_mono with "BIGp@V0'"); [done|]. iIntros "BIG".
      iDestruct (big_sepL_snoc with "BIG") as "[H _]". iFrame "H". }
    { rewrite drop_app_le; [|lia]. iDestruct (big_sepL_snoc with "BIG_marked") as "[H _]". iFrame "H". }
    { iModIntro. iDestruct (big_sepL_snoc with "BIG_GBI") as "[H _]". iFrame "H". }
    iClear "IH IH1".

    destruct (decide (pidx = length p - 1)) as [->|NEQpidx'].
    - (* Base case: current node is first logically deleted node *)
      destruct (le_lt_dec (length LP2) (S idxlip)) as [LE|LT].
      { apply lookup_lt_Some in LP2idxlip as LTidxlip.
        iDestruct "SInv2" as (????) "(_ & _ & NIγt & (_ & %LASTLP2 & _ & %EQninfotub))".
        rewrite last_lookup' (_: length LP2 - 1 = idxlip) in LASTLP2; [|lia].
        rewrite LP2idxlip in LASTLP2. inversion LASTLP2. subst γt. clear LASTLP2.
        iDestruct (NodeInfo_agree_1 with "NIlip NIγt") as %<-. lia. }

      rewrite -lookup_lt_is_Some in LT. destruct LT as [γnp LP2Sidxlip].
      iDestruct (big_sepL_lookup with "HLP2") as "H"; [exact LP2idxlip|].
      iDestruct ("H" with "[]") as "H".
      { iPureIntro. rewrite (_: (idxlip + 1) = S idxlip); [done|lia]. }
      iDestruct "H" as (? ninfonp nnp ???????) "(#NIlip' & #NIγnp & [%EQlocninfonp %LTkeyninfolipninfonp] & EINFO &
        %EV & #el2↪γwm' & _ & Hγw & %LASTesl & _)".
      iDestruct (NodeInfo_agree_1 with "NIlip NIlip'") as %<-. iClear "NIlip'".
      iDestruct (mono_list_auth_own_agree with "Hγw2 Hγw") as %[_ <-].
      rewrite last_lookup' -omo_write_op_length Eqgenl2 in LASTesl. inversion LASTesl. subst elf. clear LASTesl.
      iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
      rewrite eVl2EV in EV. inversion EV. subst nnp tval Vm. clear EV.
      rename H0 into EQlocninfonp.
      iDestruct (ghost_map_elem_agree with "el2↪γwm el2↪γwm'") as %<-. iClear "el2↪γwm'".
      iDestruct (NodeInfo_agree_1 with "NIγn2 NIγnp") as %<-. iClear "NIγnp".

      iDestruct ("CONp" $! (length p - 1) with "[]") as "H".
      { iPureIntro. rewrite Nat.sub_add; [|lia].
        rewrite lookup_app_1_eq lookup_app_l; [|lia]. done. }
      iDestruct "H" as (?) "(NI & lip↪γwm & _)".
      iDestruct (NodeInfo_agree_1 with "NIlip NI") as %<-. iClear "NI".

      iDestruct (big_sepL_lookup_obj _ _ (length p - 1) with "BIGp@V0'") as "H".
      { rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in Hpidx. }
      iDestruct "H" as (?) "[WRlip _]". clear eVl.
      iEval (rewrite view_at_objective_iff) in "WRlip".
      iDestruct "WRlip" as (??) "(NI & Hγw◯ & %lipIN)".
      iDestruct (NodeInfo_agree_1 with "NIlip NI") as %<-. iClear "NI".
      rewrite elem_of_list_lookup in lipIN. destruct lipIN as [gen Hgen].
      iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDX"; [exact Hgen|].
      iDestruct (mono_list_auth_idx_lookup with "Hγw2 IDX") as %Hgen'.

      iDestruct (big_sepL_lookup _ _ (length p - 1) with "BIG_GBI") as "H".
      { rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in Hpidx. }
      iDestruct "H" as (?) "(NI & _ & _ & (%& %ninfolic & lip↪γwm' & NIlic & _ & GBIlic))".
      iDestruct (NodeInfo_agree_1 with "NIlip NI") as %<-. iClear "NI".
      iDestruct (ghost_map_elem_agree with "lip↪γwm lip↪γwm'") as %<-. iClear "lip↪γwm'".

      iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact Hgen'|].
      iDestruct "H" as (??????) "(EINFO & _ & [%EV _] & _ & lip↪γwm' & NIlic' & %EQlocninfolic & _)".
      iDestruct (OmoEinfo_agree with "lip✓eVlip EINFO") as %<-. iClear "EINFO".
      rewrite EV in eVlipEV. inversion eVlipEV. subst node' tval. clear eVlipEV.
      rename H0 into EQlocninfolic.
      iDestruct (ghost_map_elem_agree with "lip↪γwm lip↪γwm'") as %<-. iClear "lip↪γwm'".
      iDestruct (NodeInfo_agree_1 with "NIlic NIlic'") as %<-. iClear "NIlic'".

      rewrite EQlocninfolic -EQlocninfo2.
      iDestruct (rcu.(GuardedBlockInfo_agree) with "GBIγn2 GBIlic") as %EQ.
      iDestruct (NodeInfo_agree_2 with "NIγn2 NIlic") as %[-> ->]; [done|].

      iPureIntro.
      rewrite (_: drop (S (length p - 1)) (node <$> p ++ [lic]) = [lic.(node)]); last first.
      { rewrite fmap_app /= drop_app_ge; [|rewrite fmap_length; lia].
        rewrite fmap_length (_: S (length p - 1) - length p = 0); [|lia].
        rewrite drop_0. done. }
      rewrite app_length /= (_: idxlip + (length p + 1) - (length p - 1) = idxlip + 2); [|lia].
      erewrite drop_S; last first.
      { rewrite lookup_take_Some. split; [done|]. lia. }
      rewrite drop_ge; [done|]. rewrite take_length. lia.
    - (* Inductive case *)
      iDestruct "SInv2" as (????) "(_ & _ & NIγt & (_ & %LASTLP2 & _ & %EQninfotub))".
      rewrite last_lookup' in LASTLP2.

      have [lif' LASTp] : is_Some (last p).
      { rewrite last_is_Some. unfold not. intros. subst p. done. }
      rewrite last_lookup' in LASTp.

      apply (f_equal ((!!) (length p - pidx - 2))) in EQpLP2 as Hlookup.
      rewrite !lookup_drop (_: S pidx + (length p - pidx - 2) = length p - 1) in Hlookup; [|lia].
      rewrite list_lookup_fmap LASTp in Hlookup.
      rewrite (_: S idxlip + (length p - pidx - 2) = idxlip + length p - pidx - 1) in Hlookup; [|lia].
      symmetry in Hlookup. rewrite lookup_take_Some in Hlookup. destruct Hlookup as [Hlookup _].
      apply lookup_lt_Some in Hlookup as LTLP2.

      (* Prove that `LP2` has also the next element *)
      destruct (le_lt_dec (length LP2) (idxlip + length p - pidx)) as [LE|LT].
      { (* Derive contradiction *)
        rewrite (_: idxlip + length p - pidx - 1 = length LP2 - 1) in Hlookup; [|lia].
        rewrite LASTLP2 in Hlookup. inversion Hlookup. subst γt. clear Hlookup.

        iDestruct (big_sepL_lookup_obj _ _ (length p - 1) with "BIGp@V0'") as "H".
        { rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in LASTp. }
        iDestruct "H" as (?) "[WR _]". clear eVl.
        iEval (rewrite view_at_objective_iff) in "WR".
        iDestruct "WR" as (ninfolif' ?) "(NIlif' & Hγw◯ & %lif'IN)".
        rewrite elem_of_list_lookup in lif'IN. destruct lif'IN as [gen Hgen].
        iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDX"; [exact Hgen|].
        iDestruct (NodeInfo_agree_1 with "NIγt NIlif'") as %<-. iClear "NIγt".

        iDestruct (ReachableInv_NodeInfo with "Hγr2 NIlif'") as %lif'NI2.
        destruct (decide (lif'.(node) = lip.(node))) as [EQnode|NEQnode].
        { rewrite EQnode. iDestruct (NodeInfo_agree_1 with "NIlip NIlif'") as %<-. lia. }
        iDestruct (big_sepS_elem_of _ _ lif'.(node) with "Hnodes2") as "H"; [set_solver +lif'NI2 NEQnode|].
        iDestruct "H" as (???????) "(_ & _ & _ & NI & _ & Hγw & _ & #Link & _)".
        iDestruct (NodeInfo_agree_1 with "NIlif' NI") as %<-. iClear "NI".
        iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hgen'.
        iEval (rewrite decide_False; [|lia]) in "Link".

        iDestruct (big_sepL_lookup _ _ (length p - 1 - S pidx) with "BIG_marked") as "H".
        { rewrite lookup_drop (_: S pidx + (length p - 1 - S pidx) = length p - 1); [|lia].
          rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in LASTp. }
        iDestruct "H" as (??) "[EINFO %EV]".

        iDestruct "Link" as (?) "[EINFO' [%Hwr %EV']]".
        rewrite Hwr in Hgen'. destruct gen; [|done]. inversion Hgen'.
        iDestruct (OmoEinfo_agree with "EINFO EINFO'") as %<-. iClear "EINFO'".
        rewrite EV' in EV. inversion EV. }

      rewrite -lookup_lt_is_Some in LT. destruct LT as [γn Hγn].
      iDestruct (big_sepL_lookup with "HLP2") as "H"; [exact Hlookup|].
      iDestruct ("H" with "[]") as "H". { iPureIntro. rewrite Nat.sub_add; [|lia]. done. }
      iDestruct "H" as (ninfolif' ninfon n ???????) "(#NIlif' & #NIγn & [%EQlocninfon %LTkeyninfolif'ninfon] & #elf✓eVlf &
        %eVlfEV & #elf↪γwm & _ & Hγw & %LASTesl & _)".

      iDestruct (ReachableInv_NodeInfo with "Hγr2 NIlif'") as %lif'NI2.
      destruct (decide (lif'.(node) = lip.(node))) as [EQnode|NEQnode].
      { rewrite EQnode. iDestruct (NodeInfo_agree_1 with "NIlip NIlif'") as %<-. iClear "NIlif'".
        iDestruct ("INCkey" $! pidx (length p - 1) with "[]") as "H".
        { iPureIntro. rewrite !lookup_app_l; [|lia..]. split_and!; try done. lia. }
        iDestruct "H" as (??) "(NI1 & NI2 & %LT)". rewrite EQnode.
        iDestruct (NodeInfo_agree_1 with "NI1 NI2") as %<-. lia. }

      iDestruct (big_sepS_elem_of _ _ lif'.(node) with "Hnodes2") as "H"; [set_solver +lif'NI2 NEQnode|].
      iDestruct "H" as (nf' ??????) "(_ & _ & _ & NI & _ & Hγw' & _ & #Link & _)".
      iDestruct (NodeInfo_agree_1 with "NIlif' NI") as %<-. iClear "NI".
      iDestruct (mono_list_auth_own_agree with "Hγw Hγw'") as %[_ ->].

      (* Use the fact that marked edge should be the latest edge *)
      iDestruct (big_sepL_lookup _ _ (length p - 1 - S pidx) with "BIG_marked") as "H".
      { rewrite lookup_drop (_: S pidx + (length p - 1 - S pidx) = length p - 1); [|lia].
        rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in LASTp. }
      iDestruct "H" as (??) "[EINFO %EV]".
     iDestruct (big_sepL_lookup_obj _ _ (length p - 1) with "BIGp@V0'") as "H".
      { rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in LASTp. }
      iDestruct "H" as (?) "[WR _]". clear eVl0.
      iEval (rewrite view_at_objective_iff) in "WR".
      iDestruct "WR" as (??) "(NI & Hγw◯ & %lif'IN)".
      iDestruct (NodeInfo_agree_1 with "NIlif' NI") as %<-. iClear "NI".
      rewrite elem_of_list_lookup in lif'IN. destruct lif'IN as [gen Hgen].
      iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDX"; [exact Hgen|].
      iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hgen'.

      iDestruct (logical_deletion_last_message with "Hγw Link EINFO") as %LASTesl'.
      { rewrite elem_of_list_lookup. by eexists. } { rewrite EV. done. } { done. }
      rewrite LASTesl in LASTesl'. inversion LASTesl'. subst elf. clear LASTesl'.

      iDestruct ("CONp" $! (length p - 1) with "[]") as "H".
      { iPureIntro. rewrite Nat.sub_add; [|lia]. rewrite lookup_app_1_eq.
        rewrite lookup_app_l; [|lia]. done. }
      iDestruct "H" as (?) "(NI & elf↪γwm' & _)".
      iDestruct (NodeInfo_agree_1 with "NIlif' NI") as %<-. iClear "NI".
      iDestruct (ghost_map_elem_agree with "elf↪γwm elf↪γwm'") as %->. iClear "elf↪γwm'".

      iPureIntro.
      rewrite (_: drop (S pidx) (node <$> p ++ [lic]) = drop (S pidx) (node <$> p) ++ [lic.(node)]); last first.
      { rewrite fmap_app /= drop_app_le; [done|]. rewrite fmap_length. lia. }
      rewrite (_: drop (S idxlip) (take (idxlip + length (p ++ [lic]) - pidx) LP2)
                  = drop (S idxlip) (take (idxlip + length p - pidx) LP2) ++ [lic.(node)]); last first.
      { rewrite (_: idxlip + length (p ++ [lic]) - pidx = S (idxlip + length p - pidx)); last first.
        { rewrite app_length /=. lia. }
        erewrite take_S_r; [|done]. rewrite drop_app_le; [done|].
        rewrite take_length. lia. }
      rewrite EQpLP2. done. }

  (* Prove that there are some logically deleted nodes between prev and curr *)
  iAssert (⌜ pidx ≠ length p - 1 ⌝)%I with "[-]" as %NEQpdixLAST.
  { iIntros (?). subst pidx. rewrite -last_lookup' LASTp in Hpidx. inversion Hpidx. subst lip. clear Hpidx.
    iDestruct (OmoEinfo_agree with "lif✓eVlif lip✓eVlip") as %<-. iClear "lip✓eVlip".
    rewrite eVlifEV in eVlipEV. inversion eVlipEV. done. }

  iAssert (⌜ LP2 !! (idxlip + length p - pidx)%nat = Some γnf ⌝)%I with "[-]" as %LP2γnf.
  { apply (f_equal ((!!) (length p - pidx - 2))) in EQpLP2 as Hlookup.
    rewrite last_lookup' in LASTp. apply lookup_lt_Some in Hpidx as LTpidx.
    rewrite -fmap_drop list_lookup_fmap lookup_drop in Hlookup.
    rewrite (_: S pidx + (length p - pidx - 2) = length p - 1) in Hlookup; [|lia].
    rewrite LASTp in Hlookup. symmetry in Hlookup.
    rewrite lookup_drop lookup_take_Some in Hlookup. destruct Hlookup as [Hlookup _].
    apply lookup_lt_Some in Hlookup as LTLP2.

    (* Prove that next element in LP2 exists *)
    destruct (le_lt_dec (length LP2) (idxlip + length p - pidx)) as [LE|LT].
    { (* Derive contradiction for this case *)
      rewrite (_: S idxlip + (length p - pidx - 2) = length LP2 - 1) in Hlookup; [|lia].
      iDestruct "SInv2" as (????) "(_ & _ & NIγt & (_ & %LASTLP2 & _ & %EQninfotub))".
      rewrite last_lookup' in LASTLP2.
      rewrite LASTLP2 in Hlookup. inversion Hlookup. subst γt. clear Hlookup.
      iDestruct (NodeInfo_agree_1 with "NIlif NIγt") as %<-. iClear "NIγt".

      iDestruct (ReachableInv_NodeInfo with "Hγr2 NIlif") as %lifNI2.
      destruct (decide (lif.(node) = lip.(node))) as [EQnode|NEQnode].
      { rewrite EQnode. iDestruct (NodeInfo_agree_1 with "NIlip NIlif") as %<-. lia. }
      iDestruct (big_sepS_elem_of _ _ lif.(node) with "Hnodes2") as "H"; [set_solver +lifNI2 NEQnode|].
      iDestruct "H" as (nlif ??????) "(_ & HMwr & %VALdomMwr & NI & [%EQlocninfolif _] & Hγw & _ & #Link & _)".
      iDestruct (NodeInfo_agree_1 with "NIlif NI") as %<-. iClear "NI".
      iEval (rewrite decide_False; [|lia]) in "Link".

      iDestruct (ghost_map_lookup with "HMwr lif↪γwm") as %lifMwr.
      have lifIN : lif.(eid) ∈ omo_write_op omol.
      { rewrite -VALdomMwr elem_of_dom lifMwr. done. }
      rewrite elem_of_list_lookup in lifIN. destruct lifIN as [gen Hgen].

      iDestruct "Link" as (?) "[EINFO [%Hwr %EV]]".
      rewrite Hwr in Hgen. destruct gen; [|done]. inversion Hgen.
      iDestruct (OmoEinfo_agree with "lif✓eVlif EINFO") as %<-. iClear "EINFO".
      rewrite EV in eVlifEV. inversion eVlifEV. }

      rewrite -lookup_lt_is_Some in LT. destruct LT as [γn Hγn].
      iDestruct (big_sepL_lookup with "HLP2") as "H"; [exact Hlookup|].
      iDestruct ("H" with "[]") as "H".
      { iPureIntro. rewrite (_: S idxlip + (length p - pidx - 2) + 1 = idxlip + length p - pidx); [|lia]. done. }
      iDestruct "H" as (ninfolif' ninfon n ???????) "(#NIlif' & #NIγn & [%EQlocninfon %LTkeyninfolif'ninfon] & #elf✓eVlf &
        %eVlfEV & #elf↪γwm & _ & Hγw & %LASTesl & _)".
      iDestruct (NodeInfo_agree_1 with "NIlif NIlif'") as %<-. iClear "NIlif'".

      iDestruct (ReachableInv_NodeInfo with "Hγr2 NIlif") as %lifNI2.
      destruct (decide (lif.(node) = lip.(node))) as [EQnode|NEQnode].
      { rewrite EQnode. iDestruct (NodeInfo_agree_1 with "NIlip NIlif") as %<-. iClear "NIlif".
        iDestruct ("INCkey" $! pidx (length p - 1) with "[]") as "H".
        { iPureIntro. split_and!; try done. lia. }
        iDestruct "H" as (??) "(NI1 & NI2 & %LT)". rewrite EQnode.
        iDestruct (NodeInfo_agree_1 with "NI1 NI2") as %<-. lia. }

      iDestruct (big_sepS_elem_of _ _ lif.(node) with "Hnodes2") as "H"; [set_solver +lifNI2 NEQnode|].
      iDestruct "H" as (nf' ??????) "(_ & _ & _ & NI & _ & Hγw' & _ & #Link & _)".
      iDestruct (NodeInfo_agree_1 with "NIlif NI") as %<-. iClear "NI".
      iDestruct (mono_list_auth_own_agree with "Hγw Hγw'") as %[_ ->].

      (* Use the fact that marked edge should be the latest edge *)
      iDestruct (big_sepL_lookup _ _ (length p - 1 - S pidx) with "BIG_marked") as "H".
      { rewrite lookup_drop (_: S pidx + (length p - 1 - S pidx) = length p - 1); [|lia]. done. }
      iDestruct "H" as (??) "[EINFO %EV]".
     iDestruct (big_sepL_lookup_obj _ _ (length p - 1) with "BIGp@V0'") as "H"; [done|].
      iDestruct "H" as (?) "[WR _]". clear eVl0.
      iEval (rewrite view_at_objective_iff) in "WR".
      iDestruct "WR" as (??) "(NI & Hγw◯ & %lifIN)".
      iDestruct (NodeInfo_agree_1 with "NIlif NI") as %<-. iClear "NI".
      rewrite elem_of_list_lookup in lifIN. destruct lifIN as [gen Hgen].
      iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDX"; [exact Hgen|].
      iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hgen'.

      iDestruct (logical_deletion_last_message with "Hγw Link EINFO") as %LASTesl'.
      { rewrite elem_of_list_lookup. by eexists. } { rewrite EV. done. } { done. }
      rewrite LASTesl in LASTesl'. inversion LASTesl'. subst elf. clear LASTesl'.

      iDestruct (ghost_map_elem_agree with "lif↪γwm elf↪γwm") as %<-. iClear "elf↪γwm".
      iPureIntro. done. }

  (* Update the invariant *)
  iDestruct (OmoLt_get_append_w _ _ _ _ _ _ (length El2) with "[Ml2●] el2✓eVl2") as "#el2<eln2".
  { rewrite -lookup_omo_wr_event in Eqgenl2. eapply lookup_omo_event_valid in Eqgenl2; [|done].
    unfold not. intros. subst el2. rewrite lookup_lt_is_Some in Eqgenl2. lia. }
  { rewrite Homol2. iFrame. }
  iPoseProof "NIlip" as "(_ & _ & Tnp)".
  iDestruct (ShadowedBy_overwrite with "Tnp el2<eln2") as "#el2←eln2".
  iMod (ghost_map_insert_persist (length El2) γnf with "HMwr2") as "[HMwr2 #eln2↪γwm]".
  { rewrite -not_elem_of_dom. unfold not. intros IN. rewrite VALdomMwr2 in IN.
    rewrite elem_of_list_lookup in IN. destruct IN as [i Hi].
    rewrite -lookup_omo_wr_event in Hi.
    eapply lookup_omo_event_valid in Hi as H; [|done].
    rewrite lookup_lt_is_Some in H. lia. }

  iMod (physical_deletion_LP_update with "⊒V2 IRD HkN2 HLP2 SInv2 Hnodes2 Hγr2 Hγp2 Hγkn2 LPBI2 [] NIlip Hγw2
    Linkl2 eln2↪γwm el2←eln2 el2✓eVl2 eln2✓eVln2 el2<eln2 [] NIγnf") as (LPN2') "(HkN2 & HLP2' & BIG_Perm &
    #SInv2' & Hnodes2 & Hγr2 & Hγp2 & Hγkn2 & Hγw2 & #ninfolip↦rcu & #eln2↦ₗγnf & #ICEkeyv2 & #BIG_ICE & [%VALLP2' %SubLPN2'LPN2])".
  { done. } { done. } { done. } { solve_ndisj. } { done. } { done. } { done. } { apply lookup_lt_Some in Hpidx. lia. }
  { rewrite last_lookup' -omo_write_op_length. done. } { eexists. rewrite eVl2EV. done. } { rewrite eVln2EV. done. }
  { solve_lat. } { solve_lat. } { done. } { lia. }
  { iApply big_sepL_forall. iIntros (idx n Hn).
    rewrite -EQpLP2 lookup_drop in Hn.
    apply lookup_lt_Some in Hn as LTidx. rewrite fmap_length in LTidx.
    have [li Hli] : is_Some (p !! (S pidx + idx)) by rewrite lookup_lt_is_Some.
    rewrite list_lookup_fmap Hli in Hn. inversion Hn. subst n. clear Hn.

    iDestruct (big_sepL_lookup _ _ idx with "BIG_marked") as "H"; [by rewrite lookup_drop|].
    iDestruct "H" as (??) "[li✓eVl %eVlEV]".
    iDestruct (big_sepL_lookup_obj _ _ (S pidx + idx) with "BIGp@V0'") as "H"; [done|].
    iDestruct "H" as (?) "(WRli & li✓eVl' & _ & ⊒eVl@V0')".
    iEval (rewrite view_at_objective_iff) in "WRli li✓eVl'".
    iDestruct (OmoEinfo_agree with "li✓eVl li✓eVl'") as %<-. iClear "li✓eVl'".
    iDestruct "WRli" as (??) "(NIli & Hγw◯ & %liIN)".
    rewrite elem_of_list_lookup in liIN. destruct liIN as [gen Hgen].
    iDestruct (mono_list_lb_own_le (take (S gen) esl) with "Hγw◯") as "Hγw◯'"; [apply prefix_take|].

    destruct (loc_event_msg eVl.(omo_event.type)) as [v Vm] eqn:eVlEV'.
    simpl in eVlEV. subst v. rename eVlEV' into eVlEV.
    iEval (rewrite /= view_at_unfold monPred_at_in) in "⊒eVl@V0'".
    iDestruct "⊒eVl@V0'" as %LeVmV0'.

    repeat iExists _. iFrame "NIli Hγw◯' li✓eVl". iPureIntro.
    erewrite take_S_r; [|done]. rewrite last_snoc eVlEV. split_and!; try done.
    clear -LeVmV0' LeV0'V0''' LeV0'''Vl1V1 LeV1V1'' LeV1''V1''' LeV1'''V1''''' LeV1'''''V2. solve_lat. }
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
      repeat iExists _. iFrame "eln2✓eVln2 NIγnf eln2↪γwm eln2↦ₗγnf BIG_ICE ninfolip↦rcu".
      iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL.
      + iApply (OmoEview_mono_obj with "⊒iMnp'@V2"); set_solver-.
      + iPureIntro. rewrite eVln2EV. split; [done|]. by left.
      + rewrite -omo_write_op_length (_: length omol2 = S (length omol2 - 1)); [|lia].
        iDestruct (mono_list_idx_own_get (length omol2 - 1) with "Hγw2◯") as "IDX".
        { rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in Eqgenl2. }
        repeat iExists _. iFrame "IDX el2✓eVl2". iPureIntro. rewrite eVl2EV. done.
      + iPureIntro. done.
      + iSplitL.
        { clear -LeninfofV0' LeV0'V0''' LeV0'''Vl1V1 LeV1V1'' LeV1''V1''' LeV1'''V1''''' LeV1'''''V2.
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

  (* Now retire all nodes we've just detached *)
  iModIntro. iClear "IH1".
  wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_read.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read.

  (* Prepare a loop invariant *)
  iAssert (∃ idx lidx eVlidx nidx tidx,
    OmoEinfo lidx.(node) lidx.(eid) eVlidx ∗
    ⌜ idx = pidx ∧ nidx = ninfo2.(node_loc) ∧ pidx ≤ idx ∧ p !! idx = Some lidx
    ∧ (loc_event_msg eVlidx.(omo_event.type)).1 = #(Some nidx &ₜ tidx) ⌝)%I
    with "[-]" as (?????) "[#lidx✓eVlidx (%EQ1 & %EQ2 & %LEpidxidx & %Hidx & %eVlidxEV)]".
  { iExists pidx,_,_,_,_. iFrame "lip✓eVlip". iPureIntro. split_and!; try done. }

  rewrite -{3}EQ2. clear EQ2.
  iEval (rewrite (_: S idxlip = S idxlip + idx - pidx); [|lia]) in "BIG_Perm". clear EQ1.
  iLöb as "IH" forall (idx lidx eVlidx nidx tidx LEpidxidx Hidx eVlidxEV) "lidx✓eVlidx".
  wp_pures. destruct (decide (nidx = nf)) as [->|NEQnidxnf]; last first.
  { (* There are more nodes to be retired. Retire this node and proceed to next iteration *)
    rewrite (@bool_decide_false (loc_to_tagged_loc nidx = loc_to_tagged_loc nf)); last first.
    { unfold not. intros H. inversion H. done. }

    apply lookup_lt_Some in Hidx as LTidx.
    destruct (decide (idx = length p - 1)) as [->|NEQidx].
    { (* Derive contradiction *)
      rewrite -last_lookup' LASTp in Hidx. inversion Hidx. subst lidx. clear Hidx.
      iDestruct (OmoEinfo_agree with "lif✓eVlif lidx✓eVlidx") as %<-. iClear "lidx✓eVlidx".
      rewrite eVlifEV in eVlidxEV. inversion eVlidxEV. done. }

    have [lsidx HSidx] : is_Some (p !! (idx + 1)) by rewrite lookup_lt_is_Some; lia.
    iDestruct ("CONp" $! idx with "[]") as "H"; [done|].
    iDestruct "H" as (ninfoidx) "(NIlidx & lidx↪γwm & _)".
    iDestruct (big_sepL_lookup with "BIG_GBI") as "H"; [exact Hidx|].
    iDestruct "H" as (?) "(NIlidx' & _ & _ & (%& %ninfosidx & lidx↪γwm' & NIlsidx & BIlsidx & GBIlsidx))".
    iDestruct (NodeInfo_agree_1 with "NIlidx NIlidx'") as %<-. iClear "NIlidx'".
    iDestruct (ghost_map_elem_agree with "lidx↪γwm lidx↪γwm'") as %<-. iClear "lidx↪γwm'".

    (* Read next node in the logically deleted chain *)
    wp_pure _ credit:"£". wp_pures. rewrite shift_0. wp_bind (!ʳˡˣ _)%E.

    (* Inv access 3 *)
    Local Opaque HarrisInternalInv.
    iInv "HInv" as "H" "Hclose".
    Local Transparent HarrisInternalInv.
    iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
    iDestruct "H" as (γkn3 γr3 γp3 γni3 γag3 lb3 ub3 γrdom3 lrdom3 kN3 LP3 LPN3 NI3 Mag3) "(Hγg' & Hγr3 &
      Hγkn3 & Hγp3 & Hγni3 & Hγag3 & HkN3 & Hnodes3 & HLP3 & #SInv3 & SND3 & (%VALdom3 & %VALLP3 & %SubLPN3NG3))".
    iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
    destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".

    iAssert (⌜ ninfosidx.(base_view) ⊑ V0' ∧ ninfosidx.(node_loc) = nidx ⌝)%I
      with "[-]" as %[LeninfosidxV0' EQlocninfosidx].
    { iDestruct (ReachableInv_NodeInfo with "Hγr3 NIlidx") as %lidxNI3.
      iDestruct (big_sepS_elem_of with "Hnodes3") as "H"; [exact lidxNI3|].
      iDestruct "H" as (nlidx ??????) "(_ & HMwr & %VALdomMwr & NI & _ & Hγw & _ & #Link & _)".
      iDestruct (NodeInfo_agree_1 with "NIlidx NI") as %<-. iClear "NI".
      iDestruct (ghost_map_lookup with "HMwr lidx↪γwm") as %lidxMwr.
      have lidxIN : lidx.(eid) ∈ omo_write_op omol by rewrite -VALdomMwr elem_of_dom lidxMwr.
      rewrite elem_of_list_lookup in lidxIN. destruct lidxIN as [gen Hgen].

      destruct (decide (ninfoidx.(node_key) ≠ ub)) as [CONDub|CONDub]; last first.
      { iDestruct "Link" as (?) "[EINFO [%Hwr %EV]]".
        rewrite Hwr in Hgen. destruct gen; [|done]. inversion Hgen.
        iDestruct (OmoEinfo_agree with "lidx✓eVlidx EINFO") as %<-. iClear "EINFO".
        rewrite EV in eVlidxEV. inversion eVlidxEV. }

      iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hgen|].
      iDestruct "H" as (??????) "(EINFO & _ & [%EV _] & _ & lidx↪γwm' & NIlsidx' & %EQloc & _ & _ & [%Le _] & _)".
      iDestruct (OmoEinfo_agree with "lidx✓eVlidx EINFO") as %<-. iClear "EINFO".
      rewrite EV in eVlidxEV. inversion eVlidxEV. subst node' tval. clear eVlidxEV. rename EV into eVlidxEV.
      iDestruct (ghost_map_elem_agree with "lidx↪γwm lidx↪γwm'") as %<-. iClear "lidx↪γwm'".
      iDestruct (NodeInfo_agree_1 with "NIlsidx NIlsidx'") as %<-. iClear "NIlsidx'".

      iDestruct (big_sepL_lookup_obj with "BIGp@V0'") as "H"; [exact Hidx|].
      iDestruct "H" as (?) "(_ & EINFO & _ & ⊒eVlidx@V0')".
      iEval (rewrite view_at_objective_iff) in "EINFO".
      iDestruct (OmoEinfo_agree with "lidx✓eVlidx EINFO") as %<-. iClear "EINFO".
      iEval (rewrite eVlidxEV /= view_at_unfold monPred_at_in) in "⊒eVlidx@V0'".
      iDestruct "⊒eVlidx@V0'" as %LeVmV0'. iPureIntro. split; [|done]. solve_lat. }

    iDestruct (ReachableInv_NodeInfo with "Hγr3 NIlsidx") as %lsidxNI3.
    iDestruct (big_sepS_elem_of_acc with "Hnodes3") as "[H Hnodes3]"; [exact lsidxNI3|].
    iDestruct "H" as (? γls3 El3 omol3 mol3 ninfo3 Mwr3) "(Ml3● & HMwr3 & %VALdomMwr3 & #NIlsidx' &
      [%EQlocninfosidx' %CONDkeyninfosidx] & Hγw3 & #RESl3@ninfosidx & #Linkl3 & Lastl3)".
    iDestruct (NodeInfo_agree_1 with "NIlsidx NIlsidx'") as %<-. iClear "NIlsidx'".
    rewrite EQlocninfosidx in EQlocninfosidx'. subst node.

    iDestruct (big_sepL_lookup_obj with "BIGp@V0'") as "H"; [exact HSidx|].
    iDestruct "H" as (?) "(WRlsidx & _ & ⊒lsidx@V0' & _)". clear eVl.
    iEval (rewrite view_at_objective_iff) in "WRlsidx".
    iDestruct (view_at_elim with "⊒V0' ⊒lsidx@V0'") as "⊒lsidx".

    iMod (rcu.(Guard_acc) with "GBIlsidx G") as "H"; [solve_ndisj|].
    iDestruct "H" as (V2') "[RES RESreturn]".
    iDestruct (view_join_elim' with "RES ⊒V2") as (V2'') "(#⊒V2'' & %LeV2V2'' & RES)".
    iEval (rewrite view_at_later) in "RES".
    iDestruct "RES" as (??) "(>NI & >%EQaid & _ & >omol3↦ & >ro↦ & >dom↦)".
    iEval (rewrite view_at_objective_iff) in "NI".
    iDestruct (NodeInfo_agree_2 with "NIlsidx NI") as %[<- <-]; [done|]. clear EQaid. iClear "NI".
    rewrite EQlocninfosidx.

    iDestruct "⊒lsidx" as (iMlsidx) "[⊒iMlsidx COND_iMlsidx]".
    wp_apply (append_only_loc_relaxed_read with "[$Ml3● $omol3↦ $⊒iMlsidx $⊒V2'']"); [solve_ndisj|].
    iIntros (el3 genl3 vl3 Vl3 V3 eVl3 eVln3)
      "(Pures & Ml3● & _ & #UBl3 & #el3✓eVl3 & #eln3✓eVln3 & #el3=eln3 & #⊒V3 & _ & _ & omol3↦)".
    iDestruct "Pures" as %(Eqgenl3 & eVl3EV & LeV2''V3 & eVln3EV & eVln3SYNC).

    iMod ("RESreturn" with "[omol3↦ ro↦ dom↦]") as "G".
    { rewrite view_join_later. iNext.
      iApply (view_join_intro_at with "[omol3↦ ro↦ dom↦] ⊒V3").
      have ? : V2' ⊔ V2'' ⊑ V3 ⊔ V2' by solve_lat.
      have ? : (V2' ⊔ V2'') ⊔ V3 = V3 ⊔ V2' by solve_lat.
      repeat iExists _. iFrame "NIlsidx HistInv omol3↦ ro↦ dom↦". done. }
    iModIntro.

    (* Prove that we've read the next node on the chain *)
    iDestruct (big_sepL_lookup _ _ (idx - pidx) with "BIG_marked") as "H".
    { rewrite lookup_drop (_: S pidx + (idx - pidx) = idx + 1); [|lia]. done. }
    iDestruct "H" as (eVlsidx nsidx) "[lsidx✓eVlsidx %eVlsidxEV]".
    iDestruct "WRlsidx" as (??) "(NI & Hγw◯ & %lsidxIN)".
    iDestruct (NodeInfo_agree_1 with "NIlsidx NI") as %<-. iClear "NI".
    rewrite elem_of_list_lookup in lsidxIN. destruct lsidxIN as [gen Hgen].
    iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDX"; [exact Hgen|].
    iDestruct (mono_list_auth_idx_lookup with "Hγw3 IDX") as %Hgen'.

    iDestruct (logical_deletion_last_message with "Hγw3 Linkl3 lsidx✓eVlsidx") as %LASTlsidx.
    { rewrite elem_of_list_lookup. by eexists. } { rewrite eVlsidxEV. done. } { done. }
    rewrite last_lookup' -omo_write_op_length in LASTlsidx.

    iEval (rewrite big_sepS_singleton) in "COND_iMlsidx".
    iDestruct "COND_iMlsidx" as (e) "[lsidx=e %eIN]".
    iDestruct (big_sepS_elem_of with "UBl3") as "e≤el3"; [exact eIN|].
    iDestruct (OmoEq_Le_trans with "lsidx=e e≤el3") as "lsidx≤el3".
    iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event (length omol3 - 1)) (wr_event genl3) with "Ml3● lsidx≤el3") as %Le.
    { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
    { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
    simpl in Le. apply lookup_lt_Some in Eqgenl3 as LTgenl3. rewrite -omo_write_op_length in LTgenl3.
    have EQ : genl3 = length omol3 - 1 by lia. subst genl3.
    rewrite Eqgenl3 in LASTlsidx. inversion LASTlsidx. subst el3. clear LASTlsidx.
    iDestruct (OmoEinfo_agree with "el3✓eVl3 lsidx✓eVlsidx") as %<-. iClear "el3✓eVl3".
    rewrite eVl3EV /= in eVlsidxEV. subst vl3.

    (* Close the invariant *)
    iDestruct ("Hnodes3" with "[Ml3● HMwr3 Hγw3 Lastl3]") as "Hnodes3".
    { repeat iExists _. iFrame "Ml3● NIlsidx RESl3@ninfosidx HMwr3".
      rewrite omo_insert_r_write_op. iFrame "Hγw3 Lastl3 Linkl3".
      iPureIntro. done. }

    iMod ("Hclose" with "[Hγr3 Hγkn3 Hγp3 Hγni3 Hγag3 HLP3 HkN3 Hnodes3 SND3]") as "_".
    { repeat iExists _. iFrame "Hγg Hγr3 Hγkn3 Hγp3 Hγni3 Hγag3 HLP3 HkN3 Hnodes3 SInv3 SND3".
      iPureIntro. done. }

    (* Retire the current node *)
    iModIntro. wp_pure _. wp_let.
    rewrite (_: drop (S (idxlip + idx) - pidx) (take (idxlip + length p - pidx) LP2)
                = lsidx.(node) :: drop (S idxlip + (idx + 1) - pidx) (take (idxlip + length p - pidx) LP2)); last first.
    { rewrite (_: S (idxlip + idx) - pidx = S (idxlip + idx - pidx)); [|lia].
      erewrite drop_S; last first.
      { rewrite lookup_take_Some. split; [|lia].
        apply (f_equal ((!!) (idx - pidx))) in EQpLP2 as Hlookup.
        rewrite -fmap_drop list_lookup_fmap lookup_drop in Hlookup.
        rewrite (_: S pidx + (idx - pidx) = idx + 1) in Hlookup; [|lia].
        rewrite HSidx /= in Hlookup. symmetry in Hlookup.
        rewrite lookup_drop lookup_take_Some in Hlookup. destruct Hlookup as [Hlookup _].
        rewrite (_: S idxlip + (idx - pidx) = S (idxlip + idx - pidx)) in Hlookup; [|lia]. done. }
      rewrite (_: S (S (idxlip + idx - pidx)) = S idxlip + (idx + 1) - pidx); [|lia]. done. }
    iSimpl in "BIG_Perm". iDestruct "BIG_Perm" as "[H BIG_Perm]".
    iDestruct "H" as (?) "[NI Perm]".
    iDestruct (NodeInfo_agree_1 with "NIlsidx NI") as %<-. iClear "NI".

    wp_apply (rcu.(rcu_domain_retire_spec) with "IRD BIlsidx [$Perm]"); [done|].
    iIntros "_". wp_seq.
    iApply ("IH" $! (idx + 1) with "[] [] [] lc↦ lc₁↦ HΦ †lic lic₃↦ lic₁↦ lic↦ lic₂↦ G BIG_Perm lsidx✓eVlsidx").
    - iPureIntro. lia.
    - iPureIntro. done.
    - iPureIntro. rewrite eVl3EV. done. }

  (* Finished iteration *)
  rewrite (@bool_decide_true (loc_to_tagged_loc nf = loc_to_tagged_loc nf)); [|done].
  wp_pures. rewrite !shift_0. wp_read. wp_write.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_write.
  wp_pures. rewrite -[Z.to_nat 3]/(3%nat). wp_read. wp_let.
  wp_apply (wp_delete _ _ _ _ [ #np; #nf; #(ninfo2.(node_loc)); #(bool_decide (ninfof.(node_key) = keyv))]%V
    with "[lic↦ lic₁↦ lic₂↦ lic₃↦ †lic]"); [solve_ndisj|simpl;lia|..].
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

End Harris_find.
