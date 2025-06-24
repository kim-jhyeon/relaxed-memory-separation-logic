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

Section Harris_delete.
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

Lemma harris_delete_spec (hfind : val) :
  harris_find_spec_weak' N rcuN rcu hfind →
  @harris_delete_spec' _ N _ _ (code_harris_operations_rcu.harris_delete rcu hfind) Key (SeenKey rcuN rcu N) rcu.
Proof.
  intros hfind_spec. rewrite /harris_delete_spec'. intros.
  rename V into V0. rename γd into γrdom. rename key into keyv.
  Local Opaque SeenKey.
  iIntros "#⊒V0 #SeenKey G" (Φ) "AU".
  Local Transparent SeenKey.

  iPoseProof "SeenKey" as (??????????????) "(Hγg & IRD & keyv↪γ & ⊒M & HInv & Iγh &
    NIγh & %EQlocninfoh & ⊒Mh0 & ⊒ninfoh & %CONDkeyv)".
  rename γk into γkeyv. rename γks into γskeyv. rename γko into γkeyvo. rename γkg into γkeyvg.

  (* Activate the guard first *)
  wp_lam. wp_apply (rcu.(guard_activate_spec) with "IRD G").
  iIntros (γrg rlV) "G".
  wp_pure _ credit:"£". wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_bind (! _)%E.

  (* Inv access 1: non-atomically read rcu location *)
  Local Opaque HarrisInternalInv.
  iInv "HInv" as "H" "Hclose".
  Local Transparent HarrisInternalInv.
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (γkn1 γr1 γp1 γni1 γag1 lb1 ub1 γrdom1 lrdom1 kN1 LP1 LPN1 NI1 Mag1) "(Hγg' & Hγr1 &
    Hγkn1 & Hγp1 & Hγni1 & Hγag1 & HkN1 & Hnodes1 & HLP1 & #SInv1 & SND1 & (%VALdom1 & %VALLP1 & %SubLPN1NG1))".
  iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
  destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".

  iDestruct (ReachableInv_NodeInfo with "Hγr1 NIγh") as %γhNI1.
  iDestruct (big_sepS_delete with "Hnodes1") as "[H Hnodes1]"; [exact γhNI1|].
  iDestruct "H" as (? γls1 El1 omol1 mol1 ninfo1 Mwr1) "(Ml1● & HMwr1 & %VALdomMwr1 & #NIγh' &
    [%EQlocninfoh' %CONDkeyninfoh] & Hγw1 & #RESl1@ninfoh & #Linkl1 & Lastl1)".
  iDestruct (NodeInfo_agree_1 with "NIγh NIγh'") as %<-. iClear "NIγh'".
  rewrite EQlocninfoh in EQlocninfoh'. subst node.

  iAssert (⌜ ninfoh.(node_key) = lb ⌝)%I with "[-]" as %EQninfohlb.
  { iDestruct "SInv1" as (????) "(Iγh' & NIγh' & _ & (_ & _ & %EQkey & _))".
    iDestruct (InitNode_agree with "Iγh Iγh'") as %<-. iClear "Iγh'".
    iDestruct (NodeInfo_agree_1 with "NIγh NIγh'") as %<-. done. }

  iPoseProof "RESl1@ninfoh" as "(_ & _ & _ & ⊒γh_dom@ninfoh & BIγh@ninfoh)".
  iDestruct (view_at_elim with "⊒ninfoh BIγh@ninfoh") as "BIγh". iClear "BIγh@ninfoh".
  iDestruct (view_at_elim with "⊒ninfoh ⊒γh_dom@ninfoh") as "⊒γh_dom".

  (* Initially protect the root node *)
  iDestruct "SND1" as (?? Vbh1) "(Iγh' & NIγh' & γh←rcu)".
  iDestruct (InitNode_agree with "Iγh Iγh'") as %<-. iClear "Iγh'".
  iDestruct (NodeInfo_agree_1 with "NIγh NIγh'") as %<-. iClear "NIγh'".
  iMod (rcu.(Guard_protect_RcuPointedBy) with "IRD G BIγh γh←rcu") as "H"; [solve_ndisj|].
  iDestruct "H" as "(G & γh←rcu & #GBIγh)".
  iAssert (SentinelNotDetached rcuN rcu γr γni γag γrdom)%I with "[γh←rcu]" as "SND1".
  { repeat iExists _. iFrame "Iγh NIγh γh←rcu". }

  iMod (rcu.(Guard_acc) with "GBIγh G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V0') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V0") as (V0'') "(#⊒V0'' & %LeV0V0'' & RES)".
  iEval (rewrite view_at_later) in "RES".
  iDestruct "RES" as (??) "(>NI & >%EQaid & #HistInv & >omol1↦ & >ro↦ & >dom↦)".
  iEval (rewrite view_at_objective_iff) in "NI HistInv".
  iDestruct (NodeInfo_agree_2 with "NIγh NI") as %[<- <-]; [done|]. clear EQaid. iClear "NI".
  rewrite EQlocninfoh.

  wp_apply (ROSeen_read_non_atomic with "[$⊒γh_dom $dom↦ $⊒V0'']"); [solve_ndisj|].
  iIntros (V1) "([_ %LeV0''V1] & #⊒V1 & dom↦)".

  iMod ("RESreturn" with "[omol1↦ ro↦ dom↦]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omol1↦ ro↦ dom↦] ⊒V1").
    have ? : V0' ⊔ V0'' ⊑ V1 ⊔ V0' by solve_lat.
    have ? : (V0' ⊔ V0'') ⊔ V1 = V1 ⊔ V0' by solve_lat.
    repeat iExists _. iFrame "NIγh HistInv omol1↦ ro↦ dom↦". done. }
  iModIntro.

  (* Close the invariant *)
  iDestruct (big_sepS_delete_2 with "[Ml1● HMwr1 Hγw1 Lastl1] Hnodes1") as "Hnodes1".
  { repeat iExists _. iFrame "Ml1● NIγh HMwr1 Hγw1 Lastl1 Linkl1 RESl1@ninfoh". done. }

  iMod ("Hclose" with "[Hγr1 Hγkn1 Hγp1 Hγni1 Hγag1 HLP1 HkN1 Hnodes1 SND1]") as "_".
  { repeat iExists _. iFrame "Hγg Hγr1 Hγkn1 Hγp1 Hγni1 Hγag1 HLP1 HkN1 Hnodes1 SInv1 SND1".
    iPureIntro. done. }

  iModIntro. wp_let. iLöb as "IH". wp_pure _ credit:"£".
  wp_apply wp_new; [done|lia|done|].
  iIntros (c) "([†c|%] & c↦ & _)"; [|lia]. wp_pures.
  rewrite !own_loc_na_vec_cons shift_0. iDestruct "c↦" as "(c0↦ & c1↦ & _)".
  wp_write. wp_pures. rewrite -[Z.to_nat 1]/(1%nat) shift_0. wp_bind (!ᵃᶜ_)%E.

  (* Inv access 2: read next field of head node *)
  Local Opaque HarrisInternalInv.
  iInv "HInv" as "H" "Hclose".
  Local Transparent HarrisInternalInv.
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (γkn2 γr2 γp2 γni2 γag2 lb2 ub2 γrdom2 lrdom2 kN2 LP2 LPN2 NI2 Mag2) "(Hγg' & Hγr2 &
    Hγkn2 & Hγp2 & Hγni2 & Hγag2 & HkN2 & Hnodes2 & HLP2 & #SInv2 & SND2 & (%VALdom2 & %VALLP2 & %SubLPN2NG2))".
  iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
  destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".

  iDestruct (ReachableInv_NodeInfo with "Hγr2 NIγh") as %γhNI2.
  iDestruct (big_sepS_delete with "Hnodes2") as "[H Hnodes2]"; [exact γhNI2|].
  iDestruct "H" as (? γls2 El2 omol2 mol2 ninfo2 Mwr2) "(Ml2● & HMwr2 & %VALdomMwr2 & #NIγh' &
    [%EQlocninfoh' _] & Hγw2 & #RESl2@ninfoh & #Linkl2 & Lastl2)".
  iDestruct (NodeInfo_agree_1 with "NIγh NIγh'") as %<-. iClear "NIγh'".
  rewrite EQlocninfoh in EQlocninfoh'. subst node.

  (* Collect observation from Guard *)
  iAssert (|={_}=> rcu.(Guard) γrdom γrg g rlV ∗
    ∃ Mh0', SeenEdges γh Mh0' ∗
      if decide (rlV !! ninfoh.(node_aid) = None)
      then emp
      else ∃ n e,
        ⎡mono_list_idx_own ninfoh.(node_γw) n e⎤ ∗
        ⌜ rlV !! ninfoh.(node_aid) = Some n ∧ e ∈ Mh0' ⌝)%I
    with "[G]" as ">[G (%& #⊒Mh0' & #COND_Mh0')]".
  { destruct (rlV !! ninfoh.(node_aid)) as [n|] eqn:HrlV; last first.
    { iModIntro. iFrame "G". iExists _. iFrame "⊒Mh0". }

    iDestruct (view_at_intro with "BIγh") as (Vb) "[_ BIγh']".
    iMod (rcu.(Guard_seen_linked) with "G BIγh'") as "[G #>H]"; [solve_ndisj|done|].
    iClear "BIγh'". clear Vb.
    iDestruct "H" as (???) "(NI & %EQaid & IDX & ⊒e)".
    iDestruct (NodeInfo_agree_2 with "NIγh NI") as %[<- <-]; [done|].
    clear EQaid. iClear "NI".
    iDestruct (SeenEdges_union with "⊒Mh0 ⊒e") as "⊒Mh0'".

    iModIntro. iFrame "G". iExists _. iFrame "⊒Mh0'". simpl.
    repeat iExists _. iFrame "IDX". iPureIntro. split; [done|]. set_solver-. }

  (* Apply `traverse_step_pre` on the head location before acquire read *)
  have keyvkN2 : keyv ∈ dom kN2 by apply VALdom2.
  rewrite elem_of_dom in keyvkN2. destruct keyvkN2 as [x kN2keyv].
  iDestruct (big_sepM_lookup_acc with "HkN2") as "[H HkN2]"; [exact kN2keyv|].
  iDestruct "H" as (???? E2 omo2 ES2 GL2) "(-> & #keyv↪γ' & Mkeyv● & OEI2 & %COND_ES2 & H)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".

  iDestruct (OmoAuth_OmoEview with "Mkeyv● ⊒M") as %VAL_M_E2.
  iDestruct (traverse_step_pre with "OEI2 ⊒M ⊒Mh0'") as (Mh) "(%SubMh0'Mh & #⊒Mh & #M⊢Mh)".
  { rewrite elem_of_subseteq. intros e eM.
    apply VAL_M_E2 in eM as E2e. rewrite -COND_ES2 in E2e. done. }
  iDestruct ("HkN2" with "[Mkeyv● OEI2 H]") as "HkN2".
  { repeat iExists _. iFrame "Mkeyv● keyv↪γ OEI2 H". iPureIntro. split_and!; try done. }

  iMod (rcu.(Guard_acc) with "GBIγh G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V1') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V1") as (V1'') "(#⊒V1'' & %LeV1V1'' & RES)".
  iEval (rewrite view_at_later) in "RES".
  iDestruct "RES" as (??) "(>NI & >%EQaid & _ & >omol2↦ & >ro↦ & >dom↦)".
  iEval (rewrite view_at_objective_iff) in "NI".
  iDestruct (NodeInfo_agree_2 with "NIγh NI") as %[<- <-]; [done|]. clear EQaid. iClear "NI".

  iDestruct "⊒Mh" as (iMh) "[⊒iMh COND_iMh]".
  wp_apply (append_only_loc_acquire_read with "[$Ml2● $omol2↦ $⊒iMh $⊒V1'']"); [solve_ndisj|].
  iIntros (el2 genl2 vl2 Vl2 V2 eVl2 eVln2)
    "(Pures & Ml2● & _ & #UBl2 & #el2✓eVl2 & #eln2✓eVln2 & #el2=eln2 & #⊒V2 & #⊒iMh'@V2 & omol2↦)".
  iDestruct "Pures" as %(Eqgenl2 & eVl2EV & LeV1''Vl2V2 & eVln2EV & eVln2SYNC).
  iDestruct (SeenEdges_post_get with "UBl2 ⊒iMh'@V2 eln2✓eVln2 COND_iMh") as "[UBl2' ⊒Mh'@V2]".

  iMod ("RESreturn" with "[omol2↦ ro↦ dom↦]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omol2↦ ro↦ dom↦] ⊒V2").
    have ? : V1' ⊔ V1'' ⊑ V2 ⊔ V1' by solve_lat.
    have ? : (V1' ⊔ V1'') ⊔ V2 = V2 ⊔ V1' by solve_lat.
    repeat iExists _. iFrame "NIγh HistInv omol2↦ ro↦ dom↦". done. }
  iModIntro.

  iAssert (⌜ rlV !! ninfoh.(node_aid) ⊑ Some genl2 ⌝)%I with "[-]" as %HrlVninfohgenl2.
  { destruct (rlV !! ninfoh.(node_aid)) as [n|] eqn:Hn; [|iPureIntro; done].
    iAssert (⌜ n ≤ genl2 ⌝)%I with "[-]" as %LE; [|iPureIntro; done].
    iSimpl in "COND_Mh0'". iDestruct "COND_Mh0'" as (??) "[IDX [%EQ %eIN]]".
    inversion EQ. subst n0. clear EQ.
    iDestruct (mono_list_auth_idx_lookup with "Hγw2 IDX") as %He.
    iDestruct (big_sepS_elem_of _ _ e with "UBl2'") as "e≤el2"; [set_solver +eIN SubMh0'Mh|].

    iDestruct (OmoLe_Le _ _ _ _ _ _ (wr_event n) (wr_event genl2) with "Ml2● e≤el2") as %Le.
    { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
    { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
    simpl in Le. iPureIntro. lia. }

  rewrite !(@decide_True _ (ninfoh.(node_key) ≠ ub)); [|lia..].
  iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact Eqgenl2|].
  iDestruct "H" as (? n2 tval2 ? γn2 ninfo2) "(EINFO & ⊒el2@Vl2 & [%EV _] & _ & el2↪γwm & NIγn2 &
    %EQlocninfo2 & γh@genl2↦rcu & el2↦ₗγn2 & [%Leninfon2Vl2 %LTninfohninfon2] & _)".
  iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
  rewrite eVl2EV in EV. inversion EV. subst vl2 Vm. clear EV.

  (* Prove that we must read unmarked edge *)
  destruct (decide (tval2 = 0%Z)) as [->|NEQtval2]; last first.
  { (* Derive contradiction for this case *)
    iDestruct (logical_deletion_last_message _ _ _ _ _ _ _ _ _ _ ub with "Hγw2 [] el2✓eVl2") as %LAST.
    { rewrite elem_of_list_lookup. by eexists. } { rewrite eVl2EV. done. } { done. }
    { rewrite (@decide_True _ (ninfoh.(node_key) ≠ ub)); [|lia]. iFrame "Linkl2". }

    iDestruct "Lastl2" as (????) "(elf✓eVlf & [%LAST' %eVlfEV] & CASE)".
    rewrite LAST in LAST'. inversion LAST'. subst elf. clear LAST'.
    iDestruct (OmoEinfo_agree with "el2✓eVl2 elf✓eVlf") as %<-. iClear "elf✓eVlf".
    rewrite eVl2EV in eVlfEV. inversion eVlfEV. subst oloc tval. clear eVlfEV.

    iEval (rewrite decide_False; [|done]) in "CASE".
    iDestruct "CASE" as (?) "[Iγh' %NEQ]".
    iDestruct (InitNode_agree with "Iγh Iγh'") as %<-. done. }

  iDestruct (mono_list_lb_own_get with "Hγw2") as "#Hγw2◯".
  iDestruct (big_sepS_delete_2 with "[Ml2● HMwr2 Hγw2 Lastl2] Hnodes2") as "Hnodes2".
  { repeat iExists _. iFrame "Ml2● NIγh HMwr2 RESl2@ninfoh".
    rewrite omo_insert_r_write_op (@decide_True _ (ninfoh.(node_key) ≠ ub)); [|lia].
    iFrame "Hγw2 Linkl2 Lastl2". done. }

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

  (* Protect the node we've just read *)
  iMod (rcu.(Guard_protect_RcuPointsTo) with "IRD G GBIγh γh@genl2↦rcu BIγn2") as "H"; [solve_ndisj|done|].
  iDestruct "H" as "[G #GBIγn2]".

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 Hγni2 Hγag2 HLP2 HkN2 Hnodes2 SND2]") as "_".
  { repeat iExists _. iFrame "Hγg Hγr2 Hγkn2 Hγp2 Hγni2 Hγag2 HLP2 HkN2 Hnodes2 SInv2 SND2".
    iPureIntro. done. }

  iModIntro. wp_pures. wp_write.

  (* Prepare initial loop invariant for `hfind` function *)
  iAssert (HLoopInvInternal rcuN rcu [Link γh el2] 0 γr γni γag γkeyv γkeyvo M keyv γrg γrdom lrdom l n2 n2)%I
    with "[-]" as "#LInv".
  { iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL;
    last iSplitL; last iSplitL; last iSplitL; last iSplitL.
    - iSplitL; last first.
      { iIntros (i li1 li2) "[%Hi %HSi]". destruct i; done. }
      iExists _. iSplitL; [done|]. iFrame "Iγh".
    - iApply big_sepL_singleton. iExists _. iFrame "M⊢Mh UBl2'".
    - iExists _. iSplitL; [done|]. iFrame "Iγh".
    - iIntros (i j li lj) "(%Hi & %Hj & %LTij)".
      destruct i; [|done]. destruct j; [|done]. lia.
    - iExists (Link γh el2),_. iFrame "NIγh". iPureIntro. split; [done|]. lia.
    - iExists (Link γh el2),(Link γh el2),_,_,_,_,_. iFrame "NIγh el2✓eVl2".
      iPureIntro. rewrite eVl2EV. split_and!; try done.
    - iIntros (i li li') "[%Hi %HSi]". destruct i; done.
    - iApply big_sepL_singleton. iExists _. iFrame "el2✓eVl2". iSplitL; last iSplitL.
      + repeat iExists _. iFrame "NIγh Hγw2◯". iPureIntro. rewrite elem_of_list_lookup. by eexists.
      + iDestruct (view_at_mono_2 _ V2 with "⊒el2@Vl2") as "⊒el2@V2"; [solve_lat|].
        iDestruct (view_at_elim with "⊒V2 ⊒el2@V2") as "⊒el2".
        iExists _. iFrame "⊒el2". iApply big_sepS_singleton.
        iExists el2. iSplitL; [|iPureIntro; set_solver-].
        iApply (OmoEq_get_from_Einfo with "el2✓eVl2").
      + iApply monPred_in_mono; [|iFrame "⊒V2"]. simpl.
        rewrite eVl2EV /=. solve_lat.
    - iApply big_sepL_singleton. repeat iExists _. iFrame "NIγh".
      rewrite EQlocninfoh. iFrame "BIγh GBIγh".
      repeat iExists _. iFrame "el2↪γwm NIγn2".
      rewrite EQlocninfo2. iFrame "BIγn2 GBIγn2".
    - iClear "#". rewrite drop_ge; [done|]. simpl. done. }

  wp_apply (hfind_spec with "⊒V2 SeenKey Hγg keyv↪γ LInv [$c0↦ $c1↦ $G]"); try done; [lia|lia|].
  iIntros (b3 V3 omok3 stlistk3 genk3 node3 node3' γkeyvgl).
  Local Opaque SeenKey.
  iIntros (GL3 links3 li3 Vstk3 a3 a3') "(#⊒V3 & #SeenKey@V3 & c0↦ & c1↦ & #STk3◯ & #GL3◯ & #links3◯ &
    [#⊒Ili3@V3 #⊒li3@V3] & G & #GBInode3 & #GBInode3' & (%Hgenk3 & %UBgenk3 & %LeV2V3 & %LeVstk3V3 &
    %GL3genk3 & %li3links3) & Hb3)".
  Local Transparent SeenKey.

  iAssert (@{V3} OmoEview γkeyv M)%I with "[]" as "#⊒M@V3".
  { iDestruct "SeenKey@V3" as (??????????????) "(Hγg' & _ & keyv↪γ' & ⊒M@V3 & _)".
    iEval (rewrite view_at_objective_iff) in "Hγg' keyv↪γ'".
    iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
    destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & _ & <-). iClear "Hγg'".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
    inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".
    iFrame "⊒M@V3". }

  wp_pure _ credit:"£". wp_pures. rewrite shift_0. wp_read. wp_pures.
  rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_let.
  wp_apply (wp_delete _ _ _ _ [ #node3; #node3'] with "[c0↦ c1↦ †c]"); [solve_ndisj|simpl;lia|..].
  { rewrite -[Z.to_nat 2]/(2%nat) /=. iSplitR "†c"; [|by iLeft].
    rewrite own_loc_na_vec_cons own_loc_na_vec_singleton. iFrame. }

  iIntros "_". destruct b3; last first.
  { (* Cannot find `keyv`. Commit `Lookup false` *)
    wp_apply wp_fupd. wp_seq. wp_if. wp_let.
    (* Deactivate the guard *)
    wp_apply (rcu.(guard_deactivate_spec) with "IRD [$G]").
    iIntros "G". wp_pures.

    (* Inv access 4 *)
    Local Opaque HarrisInternalInv.
    iInv "HInv" as "H" "Hclose".
    Local Transparent HarrisInternalInv.
    iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
    iDestruct "H" as (γkn4 γr4 γp4 γni4 γag4 lb4 ub4 γrdom4 lrdom4 kN4 LP4 LPN4 NI4 Mag4) "(Hγg' & Hγr4 &
      Hγkn4 & Hγp4 & Hγni4 & Hγag4 & HkN4 & Hnodes4 & HLP4 & #SInv4 & SND4 & (%VALdom4 & %VALLP4 & %SubLPN4NG4))".
    iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
    destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".

    have keyvkN4 : keyv ∈ dom kN4 by apply VALdom4.
    rewrite elem_of_dom in keyvkN4. destruct keyvkN4 as [x kN4keyv].
    iDestruct (big_sepM_lookup_acc with "HkN4") as "[H HkN4]"; [exact kN4keyv|].
    iDestruct "H" as (???? Ek4 omok4 ES GL4) "(-> & #keyv↪γ' & Mkeyv● & OEI4 & %COND_ES4 &
      GL4● & CESB4 & #OEC4)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
    inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".

    iMod "AU" as (?) "[H [_ Commit]]".
    iDestruct "H" as (???????????????) "(Hγg' & keyv↪γ' & Mkeyv●')".
    iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
    destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
    inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".
    iDestruct (OmoAuth_agree with "Mkeyv● Mkeyv●'") as %(_ & <- & <- & <-).
    iCombine "Mkeyv● Mkeyv●'" as "Mkeyv●".
    iDestruct (OmoAuth_Linearizable with "Mkeyv●") as %OMO_GOODk4.
    apply omo_stlist_length in OMO_GOODk4 as EQlenSTk4.

    set opId := length Ek4.
    set M' := {[opId]} ∪ M.
    set eVop := mkOmoEvent (spec_harris_rcu.Lookup false) V3 M'.

    iDestruct (OmoAuth_OmoSnapStates with "Mkeyv● STk3◯") as %[LEomok3 LEstlistk3].
    iMod (OmoAuth_insert_ro_gen_no_Token with "Mkeyv● ⊒M@V3 []")
      as "(Mkeyv● & #⊒M'@V3 & _ & #opId✓eVop & RCOMMIT)".
    { have ? : omo.step opId eVop (false, Vstk3) (false, Vstk3).
      { apply per_key_step_Lookup; try done. }

      iPureIntro. split_and!; try done.
      - eapply prefix_lookup_Some; try done.
      - rewrite /OmoUBgen. intros. rewrite /OmoUBgen in UBgenk3.
        apply UBgenk3 in H as [eidx [Heidx LT]]. exists eidx.
        split; [|done]. eapply lookup_omo_mono; try done. }
    iDestruct (OmoHbToken_finish with "Mkeyv●") as "[Mkeyv● Mkeyv●']".

    set Ek4' := Ek4 ++ [eVop].
    set omok4' := omo_insert_r omok4 genk3 opId.

    iMod (key_op_observed_link with "OEI4 opId✓eVop [$⊒Ili3@V3 $⊒li3@V3]") as "[OEI4 #OE_opId_li3]".
    { unfold not. intros H. apply COND_ES4 in H. rewrite lookup_lt_is_Some in H. lia. }
    iDestruct ("HkN4" with "[Mkeyv● GL4● CESB4 OEI4]") as "HkN4".
    { repeat iExists _. iFrame. iFrame "keyv↪γ". iSplitL; last iSplitL; [iPureIntro;done|..].
      - iPureIntro. intros e. split.
        + intros eIN. rewrite elem_of_union elem_of_singleton in eIN.
          destruct eIN as [eIN | ->].
          * apply COND_ES4 in eIN. rewrite lookup_lt_is_Some in eIN.
            rewrite lookup_lt_is_Some app_length /=. lia.
          * rewrite lookup_lt_is_Some app_length /=. lia.
        + intros He. rewrite lookup_lt_is_Some app_length /= in He.
          destruct (decide (e = length Ek4)) as [->|NEQe].
          * set_solver-.
          * have He' : is_Some (Ek4 !! e) by rewrite lookup_lt_is_Some; lia.
            rewrite -COND_ES4 in He'. clear -He'. set_solver.
      - iIntros (e eidx Heidx).

        have [es Hes] : is_Some (omo_read_op omok4 !! genk3).
        { rewrite lookup_lt_is_Some -omo_read_op_length EQlenSTk4.
          apply lookup_lt_Some in Hgenk3. apply prefix_length in LEstlistk3.
          have H : ∀ a b c, a < b → b ≤ c → a < c by lia. eapply H; try done. }
        specialize (lookup_omo_before_insert_r _ eidx _ _ opId Hes) as Hlookup.
        destruct (decide (eidx = ro_event genk3 (length es))) as [->|NEQ].
        + rewrite lookup_omo_ro_event omo_insert_r_read_op in Heidx.
          rewrite list_lookup_alter Hes /= lookup_app_1_eq in Heidx.
          inversion Heidx. subst e. clear Heidx.

          iDestruct (mono_list_idx_own_get with "GL3◯") as "GL@genk3"; [exact GL3genk3|].
          repeat iExists _. iFrame "GL@genk3 links3◯ OE_opId_li3".
          iPureIntro. done.
        + iApply "OEC4". iPureIntro. rewrite -Hlookup. done. }

    iMod ("Commit" $! false with "[$⊒V3 Mkeyv●' RCOMMIT]") as "HΦ".
    { iSplitR "RCOMMIT"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
      - repeat iExists _. iFrame "Hγg keyv↪γ Iγh HInv NIγh IRD ⊒Mh0 ⊒ninfoh".
        iDestruct (view_at_elim with "⊒V3 ⊒M'@V3") as "$". done.
      - iPureIntro. clear -LeV0V0'' LeV0''V1 LeV1V1'' LeV1''Vl2V2 LeV2V3. solve_lat. }

    iMod ("Hclose" with "[Hγr4 Hγkn4 Hγp4 Hγni4 Hγag4 HLP4 HkN4 Hnodes4 SND4]") as "_".
    { repeat iExists _. iFrame "Hγg Hγr4 Hγkn4 Hγp4 Hγni4 Hγag4 HLP4 HkN4 Hnodes4 SInv4 SND4".
      iPureIntro. done. }

    iModIntro. iApply ("HΦ" with "G"). }

  (* Found an element, now try logical deletion *)
  wp_pures. rewrite shift_0. wp_bind (!ʳˡˣ _)%E.
  iDestruct "Hb3" as (ninfo3') "(#NIγln3' & #⊒Mli3 & (%EQlocninfo3' & %EQaidninfo3' & %EQkeyninfo3' &
    %EQgenninfo3' & %Leninfo3'V3) & #NIγln3)".

  (* Inv access 4 *)
  Local Opaque HarrisInternalInv.
  iInv "HInv" as "H" "Hclose".
  Local Transparent HarrisInternalInv.
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (γkn4 γr4 γp4 γni4 γag4 lb4 ub4 γrdom4 lrdom4 kN4 LP4 LPN4 NI4 Mag4) "(Hγg' & Hγr4 &
    Hγkn4 & Hγp4 & Hγni4 & Hγag4 & HkN4 & Hnodes4 & HLP4 & #SInv4 & SND4 & (%VALdom4 & %VALLP4 & %SubLPN4NG4))".
  iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
  destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".

  iDestruct (ReachableInv_NodeInfo with "Hγr4 NIγln3'") as %γln3'NI4.
  iDestruct (big_sepS_delete with "Hnodes4") as "[H Hnodes4]"; [exact γln3'NI4|].
  iDestruct "H" as (? γls4 El4 omol4 mol4 ninfo4 Mwr4) "(Ml4● & HMwr4 & %VALdomMwr4 & #NIγln3'0 &
    [%EQlocninfo3'0 %CONDkeyninfo3'] & Hγw4 & #RESl4@ninfo3' & #Linkl4 & Lastl4)".
  iDestruct (NodeInfo_agree_1 with "NIγln3' NIγln3'0") as %<-. iClear "NIγln3'0".
  rewrite EQlocninfo3' in EQlocninfo3'0. subst node.

  iMod (rcu.(Guard_acc) with "GBInode3' G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V3') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V3") as (V3'') "(#⊒V3'' & %LeV3V3'' & RES)".
  iEval (rewrite view_at_later) in "RES".
  iDestruct "RES" as (??) "(>NI & >%EQaid & _ & >omol4↦ & >ro↦ & >dom↦)".
  iEval (rewrite view_at_objective_iff) in "NI".
  iDestruct (NodeInfo_agree_2 with "NIγln3' NI") as %[<- <-]; [by rewrite EQaid EQaidninfo3'|].
  clear EQaid. iClear "NI".

  iDestruct "⊒Mli3" as (iMli3) "[⊒iMli3 COND_iMli3]".
  wp_apply (append_only_loc_relaxed_read with "[$Ml4● $omol4↦ $⊒iMli3 $⊒V3'']"); [solve_ndisj|].
  iIntros (el4 genl4 vl4 Vl4 V4 eVl4 eVln4)
    "(Pures & Ml4● & _ & _ & #el4✓eVl4 & _ & _ & #⊒V4 & _ & #⊒iMli4'@V4 & omol4↦)".
  iDestruct "Pures" as %(Eqgenl4 & eVl4EV & LeV3''V4 & eVln4EV & eVln4SYNC).

  iMod ("RESreturn" with "[omol4↦ ro↦ dom↦]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omol4↦ ro↦ dom↦] ⊒V4").
    have ? : V3' ⊔ V3'' ⊑ V4 ⊔ V3' by solve_lat.
    have ? : (V3' ⊔ V3'') ⊔ V4 = V4 ⊔ V3' by solve_lat.
    repeat iExists _. iFrame "NIγln3' HistInv omol4↦ ro↦ dom↦". done. }
  iModIntro.

  iEval (rewrite decide_True; [|lia]) in "Linkl4".
  iDestruct (big_sepL_lookup with "Linkl4") as "H"; [exact Eqgenl4|].
  iDestruct "H" as (? n4 tval4 Vm4 γn4 ninfo4) "(el4✓eVl4' & _ & [%eVl4EV' %CASEtval4] & _)".
  iDestruct (OmoEinfo_agree with "el4✓eVl4 el4✓eVl4'") as %<-. iClear "el4✓eVl4'".
  rewrite eVl4EV in eVl4EV'. inversion eVl4EV'. subst vl4 Vm4. clear eVl4EV' γn4 ninfo4.

  (* Close the invariant *)
  iDestruct (big_sepS_delete_2 with "[Ml4● Lastl4 Hγw4 HMwr4] Hnodes4") as "Hnodes4".
  { repeat iExists _. iFrame "Ml4● NIγln3' RESl4@ninfo3' HMwr4".
    rewrite omo_insert_r_write_op (@decide_True _ (ninfo3'.(node_key) ≠ ub)); [|lia].
    iFrame "Hγw4 Lastl4 Linkl4". iPureIntro. split_and!; try done. }

  iMod ("Hclose" with "[Hγr4 Hγkn4 Hγp4 Hγni4 Hγag4 HLP4 HkN4 Hnodes4 SND4]") as "_".
  { repeat iExists _. iFrame "Hγg Hγr4 Hγkn4 Hγp4 Hγni4 Hγag4 HLP4 HkN4 Hnodes4 SInv4 SND4".
    iPureIntro. done. }

  iModIntro. destruct CASEtval4 as [-> | ->]; last first.
  { (* Read tag ≠ 0: try again *)
    wp_let. do 2 (wp_pure _). wp_if. iApply ("IH" with "AU G"). }

  (* Read tag = 0 *)
  wp_pure _ credit:"£". wp_pures. rewrite shift_0. wp_bind (casʳᵃ(_,_,_))%E.

  (* Inv access 5 *)
  Local Opaque HarrisInternalInv.
  iInv "HInv" as "H" "Hclose".
  Local Transparent HarrisInternalInv.
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (γkn5 γr5 γp5 γni5 γag5 lb5 ub5 γrdom5 lrdom5 kN5 LP5 LPN5 NI5 Mag5) "(Hγg' & Hγr5 &
    Hγkn5 & Hγp5 & Hγni5 & Hγag5 & HkN5 & Hnodes5 & HLP5 & #SInv5 & SND5 & (%VALdom5 & %VALLP5 & %SubLPN5NG5))".
  iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
  destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".

  iDestruct (ReachableInv_NodeInfo with "Hγr5 NIγln3'") as %γln3'NI5.
  iDestruct (big_sepS_delete with "Hnodes5") as "[H Hnodes5]"; [exact γln3'NI5|].
  iDestruct "H" as (? γls5 El5 omol5 mol5 ninfo5 Mwr5) "(Ml5● & HMwr5 & %VALdomMwr5 & #NIγln3'0 &
    [%EQlocninfo3'0 _] & Hγw5 & #RESl5@ninfo3' & #Linkl5 & Lastl5)".
  iDestruct (NodeInfo_agree_1 with "NIγln3' NIγln3'0") as %<-. iClear "NIγln3'0".
  rewrite EQlocninfo3' in EQlocninfo3'0. subst node.
  iDestruct (OmoAuth_Linearizable with "Ml5●") as %OMO_GOODl5.
  iDestruct (OmoSnapOmo_get with "Ml5●") as "#Ml5◯".
  iDestruct (OmoAuth_omo_nonempty with "Ml5●") as %Nomol5.
  have NZomol5 : length omol5 ≠ 0 by destruct omol5.

  iMod (rcu.(Guard_acc) with "GBInode3' G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V4') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V4") as (V4'') "(#⊒V4'' & %LeV4V4'' & RES)".
  iEval (rewrite view_at_later) in "RES".
  iDestruct "RES" as (??) "(>NI & >%EQaid & _ & >omol5↦ & >ro↦ & >dom↦)".
  iEval (rewrite view_at_objective_iff) in "NI".
  iDestruct (NodeInfo_agree_2 with "NIγln3' NI") as %[<- <-]; [by rewrite EQaid EQaidninfo3'|].
  clear EQaid. iClear "NI".

  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅
    with "[$Ml5● $omol5↦ $⊒iMli3 $⊒V4'']"); try done; [solve_ndisj|].
  iIntros (b5 el5 genl5 vl5 Vl5 V5 mol5' omol5' eVl5 eVln5)
    "(Pures & _ & #el5✓eVl5 & #eln5✓eVln5 & Ml5● & #⊒V5 & #⊒iMli3''@V5 & omol5↦ & CASE)".
  iDestruct "Pures" as %(Eqgenl5 & eVl5EV & LeV4''V5).

  iMod ("RESreturn" with "[omol5↦ ro↦ dom↦]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omol5↦ ro↦ dom↦] ⊒V5").
    have ? : V4' ⊔ V4'' ⊑ V5 ⊔ V4' by solve_lat.
    have ? : (V4' ⊔ V4'') ⊔ V5 = V5 ⊔ V4' by solve_lat.
    repeat iExists _. iFrame "NIγln3' HistInv omol5↦ ro↦ dom↦". done. }
  iModIntro.

  iDestruct "CASE" as "[(Pures & _) | [Pures Vw5]]".
  { (* CAS failed, retry *)
    iDestruct "Pures" as %(-> & NEqvl5 & -> & Homol5 & eVln5EV & eVln5SYNC).
    iDestruct (big_sepS_delete_2 with "[Ml5● Lastl5 Hγw5 HMwr5] Hnodes5") as "Hnodes5".
    { repeat iExists _. iFrame "Ml5● NIγln3' RESl5@ninfo3' HMwr5".
      rewrite Homol5 omo_insert_r_write_op. iFrame "Hγw5 Lastl5 Linkl5".
      iPureIntro. split_and!; try done. }

    iMod ("Hclose" with "[Hγr5 Hγkn5 Hγp5 Hγni5 Hγag5 HLP5 HkN5 Hnodes5 SND5]") as "_".
    { repeat iExists _. iFrame "Hγg Hγr5 Hγkn5 Hγp5 Hγni5 Hγag5 HLP5 HkN5 Hnodes5 SInv5 SND5".
      iPureIntro. done. }

    iModIntro. wp_if. iApply ("IH" with "AU G"). }

  (* CAS success: logical deletion success → commit `Delete` event *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "Vw5" as (Vw5 (Eqmol5 & Homol5 & eVln5EV & eVln5SYNC & LeVl5V5 &
    NEqVl5V5 & NLeV5Vl5 & NEqV4''V5 & ->)) "_".
  iEval (rewrite decide_True; [|lia]) in "Linkl5".

  (* Prove that `γln3' (= li3.(node))` (current node) is on the latest path from the head *)
  iDestruct "Lastl5" as (elf5 eVlf5 oloclf5 tvallf5) "(#elf5✓eVlf5 & [%LASTelf5 %eVlf5EV] & γln3'↪γp)".
  rewrite last_lookup' -omo_write_op_length in LASTelf5.
  rewrite Eqgenl5 in LASTelf5. inversion LASTelf5. subst elf5. clear LASTelf5.
  iDestruct (OmoEinfo_agree with "el5✓eVl5 elf5✓eVlf5") as %<-. iClear "elf5✓eVlf5".
  rewrite eVl5EV in eVlf5EV. inversion eVlf5EV. subst oloclf5 tvallf5. clear eVlf5EV. simpl.
  iDestruct (ghost_map_lookup with "Hγp5 γln3'↪γp") as %γln3'LPN5.
  apply lookup_gset_to_gmap_Some in γln3'LPN5 as [γln3'LP5%VALLP5 _].
  apply elem_of_list_lookup in γln3'LP5 as [idxn3' Hidxn3'].

  (* Prove that `γln3'` is not the last node in the latest path *)
  iAssert (⌜ is_Some (LP5 !! (idxn3' + 1)%nat) ⌝)%I with "[]" as %[γl5 HSidxn3'].
  { iDestruct "SInv5" as (????) "(_ & _ & NIγt & (_ & %LASTLP5 & _ & %EQkeyninfotub))".
    rewrite lookup_lt_is_Some. destruct (le_lt_dec (length LP5) (idxn3' + 1)%nat) as [LE|LT]; [|done].
    have EQlen : length LP5 = idxn3' + 1 by apply lookup_lt_Some in Hidxn3'; lia.
    rewrite last_lookup' EQlen in LASTLP5.
    rewrite Nat.add_sub Hidxn3' in LASTLP5. inversion LASTLP5. subst γt.
    iDestruct (NodeInfo_agree_1 with "NIγln3' NIγt") as %<-. lia. }

  (* Access the invariant for `γln3'` on the latest path *)
  iDestruct (big_sepL_lookup_acc with "HLP5") as "[H HLP5]"; [exact Hidxn3'|].
  iDestruct ("H" $! γl5 with "[]") as "H"; [done|].
  iDestruct "H" as (? ninfo5 ? esl5 links5') "(%elf & %eVlf & %tval & %Vm & %Hγl5 &
    #NIγln3'a & #NIγl5 & [%EQlocninfo5 %LTkeyninfo3'ninfo5] & #elf✓eVlf & %eVlfEV & #elf↪γwm & _ &
    Hγw5' & %LASTesl5 & PBγl5 & %LASTlinks5' & γln3'↦rcu & [%EQlenHγl5 %LASTHγl5] & γl5←rcu & ILCEel5)".
  iDestruct (NodeInfo_agree_1 with "NIγln3' NIγln3'a") as %<-. iClear "NIγln3'a".
  iDestruct (mono_list_auth_own_agree with "Hγw5 Hγw5'") as %[_ <-].
  rewrite last_lookup' -omo_write_op_length in LASTesl5.
  rewrite Eqgenl5 in LASTesl5. inversion LASTesl5. subst elf. clear LASTesl5.
  iDestruct (OmoEinfo_agree with "el5✓eVl5 elf✓eVlf") as %<-. iClear "elf✓eVlf".
  rewrite eVl5EV in eVlfEV. inversion eVlfEV. subst node' tval Vm. clear eVlfEV.
  rename H0 into EQlocninfo5. iRename "elf↪γwm" into "el5↪γwm".

  (* Access the per-key invariant for `keyv` *)
  have keyvkN5 : keyv ∈ dom kN5 by apply VALdom5.
  rewrite elem_of_dom in keyvkN5. destruct keyvkN5 as [x kN5keyv].
  iDestruct (big_sepM_delete with "HkN5") as "[H HkN5]"; [exact kN5keyv|].
  iDestruct "H" as (???? Ek5 omok5 ES5 GL5) "(-> & #keyv↪γ' & Mkeyv● & OEI5 & %COND_ES5 &
    GL5● & CESB5 & #OEC5)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".

  rewrite EQkeyninfo3'.
  rewrite (_: Zseq keyv (ninfo5.(node_key) - 1) = keyv :: Zseq (keyv + 1) (ninfo5.(node_key) - 1)); last first.
  { rewrite (Zseq_split keyv keyv (ninfo5.(node_key) - 1)); try lia.
    rewrite {1}/Zseq (_: Z.to_nat (keyv - keyv + 1) = 1); [|lia]. done. }
  simpl. iDestruct "ILCEel5" as "[H ILCEel5]".
  iDestruct "H" as (GL5' bkeyv5 Vkeyv5) "[ILCEkeyv (%LASTGL5 & %LeVkeyv5Vl5 & %Hgenk4')]".
  rewrite decide_True in Hgenk4'; [|done]. destruct Hgenk4' as [EQgenninfo3'a LEGL5].
  rewrite EQgenninfo3' in EQgenninfo3'a. subst genk3. rename EQgenninfo3'a into EQgenninfo3'.
  iDestruct "ILCEkeyv" as (???? γgl5 stl5 links5) "(#keyv↪γ' & GL5●' & %LASTGL5' & Hγgl5 & %LASTlink5)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".
  iDestruct (mono_list_auth_own_agree with "GL5● GL5●'") as %[_ <-].
  iCombine "GL5● GL5●'" as "GL5●". iCombine "Hγw5 Hγw5'" as "Hγw5".

  iDestruct (mono_list_auth_lb_valid with "GL5● GL3◯") as %[_ LEGL3GL5].
  eapply (prefix_lookup_Some _ GL5) in GL3genk3 as GL5genk3; [|done].
  rewrite last_lookup' -EQgenninfo3' GL5genk3 in LASTGL5'.
  inversion LASTGL5'. subst γgl5 stl5. clear LASTGL5'.

  iAssert (⌜ bkeyv5 = true ∧ Vkeyv5 = Vstk3 ⌝)%I with "[-]" as %[-> ->].
  { iPureIntro. rewrite last_lookup' fmap_length list_lookup_fmap -EQgenninfo3' GL5genk3 in LASTGL5.
    inversion LASTGL5. done. }

  iDestruct (big_sepL_lookup_acc with "CESB5") as "[H CESB5]"; [exact GL5genk3|].
  iDestruct "H" as (??? GL5') "([%EQ %LEGL5'] & #GL5'◯ & Hγgl5' & #SBlinks5 & #BIGlinks5)".
  inversion EQ. subst γgl st. clear EQ.
  iDestruct (mono_list_auth_own_agree with "Hγgl5 Hγgl5'") as %[_ <-].
  iDestruct (mono_list_auth_lb_valid with "GL5● GL5'◯") as %[_ LEGL5'GL5].

  (* Take the other half ownership of per-key `OmoAuth` from AU *)
  iMod "AU" as (?) "[H [_ Commit]]".
  iDestruct "H" as (???????????????) "(Hγg' & keyv↪γ' & Mkeyv●')".
  iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
  destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".
  iDestruct (OmoAuth_agree with "Mkeyv● Mkeyv●'") as %(_ & <- & <- & <-).
  iCombine "Mkeyv● Mkeyv●'" as "Mkeyv●".
  iDestruct (OmoAuth_Linearizable with "Mkeyv●") as %OMO_GOOD5.
  apply omo_stlist_length in OMO_GOOD5 as EQlenST5. rewrite fmap_length in EQlenST5.

  (* Insert a new `Delete` event *)
  set opId := length Ek5.
  set M' := {[opId]} ∪ M.
  set eVop := mkOmoEvent spec_harris_rcu.Delete V5 M'.

  iDestruct (view_at_mono_2 _ V5 with "⊒M@V3") as "⊒M@V5"; [solve_lat|].
  iMod (OmoAuth_insert_last_no_Token with "Mkeyv● ⊒M@V5 []")
    as "(Mkeyv● & #⊒M'@V5 & #opId✓eVop & _ & WCOMMIT)".
  { have ? : omo.step opId eVop (true, Vstk3) (false, V5).
    { apply per_key_step_Delete; try done; solve_lat. }
    iPureIntro. split_and!; try done. }
  iDestruct (OmoHbToken_finish with "Mkeyv●") as "[Mkeyv● Mkeyv●']".

  (* Update ghost resources *)
  set Ek5' := Ek5 ++ [eVop].
  set omok5' := omo_append_w omok5 opId [].
  set stlistk5' := GL5.*2 ++ [(false, V5)].
  set li5 := Link (li3.(node)) (length El5).

  iMod (mono_list_own_alloc [li5]) as (γkg5) "[[Hγkg5 Hγkg5'] #Hγkg5◯]".
  set GL5'' := GL5 ++ [(γkg5, (false, V5))].
  iDestruct (mono_list_lb_own_get with "GL5●") as "#GL5◯".
  iMod (mono_list_auth_own_update GL5'' with "GL5●") as "[[GL5● GL5●'] #GL5''◯]"; [by apply prefix_app_r|].
  iMod (mono_list_auth_own_update (omo_write_op omol5') with "Hγw5") as "[[Hγw5 Hγw5'] #Hγw5◯]".
  { rewrite Homol5 omo_append_w_write_op. by apply prefix_app_r. }
  iMod (ghost_map_insert_persist (length El5) γl5 with "HMwr5") as "[HMwr5 #eln5↪γwm]".
  { rewrite -not_elem_of_dom. unfold not. intros H.
    rewrite VALdomMwr5 elem_of_list_lookup in H. destruct H as [i Hi].
    rewrite -lookup_omo_wr_event in Hi.
    eapply lookup_omo_event_valid in Hi; [|done].
    rewrite lookup_lt_is_Some in Hi. lia. }

  (* Update resources for reachability analysis *)
  iDestruct (OmoLt_get_append_w _ _ _ _ _ _ (length El5) with "[Ml5●] el5✓eVl5") as "#el5<eln5".
  { rewrite -lookup_omo_wr_event in Eqgenl5. eapply lookup_omo_event_valid in Eqgenl5; [|done].
    unfold not. intros. subst el5. rewrite lookup_lt_is_Some in Eqgenl5. lia. }
  { rewrite Homol5. iFrame. }
  iPoseProof "NIγln3'" as "(_ & _ & Tγln3')".
  iDestruct (ShadowedBy_overwrite with "Tγln3' el5<eln5") as "#el5←eln5".
  iPoseProof "NIγl5" as "(_ & _ & Tγl5)".
  iMod (new_link_to_existing_node with "PBγl5 [] el5←eln5 eln5✓eVln5 [] Tγl5") as "[PBγl5 #li5↦ₗγl5]";
    [done|by rewrite -EQlocninfo5 eVln5EV|].

  iMod (key_op_observed_link _ _ _ _ _ _ li5 with "OEI5 opId✓eVop []") as "[OEI5 #OE_opId_li5]".
  { unfold not. intros H. apply COND_ES5 in H. rewrite lookup_lt_is_Some in H. lia. }
  { iFrame "⊒Ili3@V3". iExists _. iFrame "⊒iMli3''@V5".
    iApply view_at_objective_iff. iApply big_sepS_singleton.
    iExists li5.(eid). iSplitL; [|iPureIntro; set_solver-].
    iApply (OmoEq_get_from_Einfo with "eln5✓eVln5"). }

  (* Do an actual commit *)
  iMod ("Commit" $! true with "[$⊒V5 Mkeyv●' WCOMMIT]") as "HΦ".
  { iSplitL "Mkeyv●'"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
    - repeat iExists _. iFrame "Hγg keyv↪γ Iγh HInv NIγh IRD ⊒Mh0 ⊒ninfoh".
      iDestruct (view_at_elim with "⊒V5 ⊒M'@V5") as "$". done.
    - iPureIntro.
      clear -LeV0V0'' LeV0''V1 LeV1V1'' LeV1''Vl2V2 LeV2V3 LeV3V3'' LeV3''V4 LeV4V4'' LeV4''V5. solve_lat. }

  (* Close the invariant *)
  iDestruct ("CESB5" with "[Hγgl5']") as "CESB5".
  { repeat iExists _. iFrame "GL5'◯ Hγgl5' SBlinks5 BIGlinks5". done. }

  iAssert (|==> PerKeyOmoInv γkn γr (delete keyv kN5) ∗ ⎡ghost_map_auth γkn 1 kN5⎤ ∗
    [∗ list] keyv'' ∈ Zseq (keyv + 1) (ninfo5.(node_key) - 1),
      ∃ GL bk Vk, IsLastCE γkn γr li3.(node) (length El5) keyv'' GL ∗
        ⌜ last GL.*2 = Some (bk, Vk) ∧ Vk ⊑ V5 ∧ bk = false ⌝)%I
        with "[HkN5 ILCEel5 Hγkn5]" as ">(HkN5 & Hγkn5 & ILCEeln5)".
  { set x := length (Zseq (keyv + 1) (ninfo5.(node_key) - 1)).
    rewrite (_: Zseq (keyv + 1) (ninfo5.(node_key) - 1) = take x (Zseq (keyv + 1) (ninfo5.(node_key) - 1))); last first.
    { rewrite take_ge; [done|lia]. }
    move: x => x. iInduction x as [|x] "IHx".
    - rewrite take_0. iModIntro. iFrame "HkN5 Hγkn5". done.
    - destruct (le_lt_dec (length (Zseq (keyv + 1) (ninfo5.(node_key) - 1))) x) as [LE|LT].
      { iClear "BIGlinks5". do 2 (rewrite take_ge; [|lia]).
        iMod ("IHx" with "HkN5 ILCEel5 Hγkn5") as "H". iModIntro. iFrame "H". }

      have [k Hk] : is_Some (Zseq (keyv + 1) (ninfo5.(node_key) - 1) !! x) by rewrite lookup_lt_is_Some.
      rewrite (take_S_r _ _ k); [|done]. rewrite !big_sepL_snoc.
      iDestruct "ILCEel5" as "[ILCEel5 H]".
      iDestruct "H" as (GL bk Vk) "[ILCEk (%LASTGL & %LeVkVl5 & %LASTGLst)]".
      have NEQk : k ≠ keyv by apply lookup_Zseq_Some in Hk as [? _]; lia.
      rewrite decide_False in LASTGLst; [|done]. subst bk.

      iAssert (⌜ k ∈ dom kN5 ⌝)%I with "[-]" as %INCLk.
      { iDestruct "ILCEk" as (???????) "(#k↪γ & GL● & %LASTGL' & Hγgl & %LASTlinks)".
        iDestruct (ghost_map_lookup with "Hγkn5 k↪γ") as %kN5k.
        iPureIntro. rewrite elem_of_dom kN5k. done. }
      iMod (IsLastCE_update with "ILCEk HkN5 el5←eln5") as "[ILCEk HkN5]".
      { rewrite dom_delete_L. set_solver +INCLk NEQk. }

      iMod ("IHx" with "HkN5 ILCEel5 Hγkn5") as "(HkN5 & Hγkn5 & ILCEeln5)".
      iModIntro. iFrame "HkN5 Hγkn5 ILCEeln5". iExists GL,false,Vk. iFrame "ILCEk".
      iPureIntro. split_and!; try done. solve_lat. }

  iAssert ([∗ list] keyv'' ∈ Zseq (keyv + 1) (ninfo5.(node_key) - 1),
    ∃ gen V, IsCE γkn li3.(node) (length El5) keyv'' gen (false, V) ∗ ⌜ V ⊑ V5 ⌝)%I
    with "[-]" as "#ICEeln5".
  { iApply (big_sepL_impl with "ILCEeln5"). iModIntro. iIntros (idx k Hk) "H".
    iDestruct "H" as (GL bk Vk) "[H (%LASTGL & %LeVkV5 & ->)]".
    iDestruct (IsLastCE_IsCE with "H") as "H"; [done|].
    repeat iExists _. iFrame "H". iPureIntro. done. }

  iPoseProof "RESl5@ninfo3'" as "(_ & _ & _ & _ & BIγln3')".
  iAssert (|={_}=> @{V5} (rcu.(RcuPointsTo) γrdom ninfo3'.(node_aid) (Hγl5 ++ [Some ninfo5.(node_aid)]) ∗
    rcu.(RcuPointedBy) γrdom ninfo5.(node_aid) {[ (node_aid ninfo3', length Hγl5) ]}))%I
    with "[γln3'↦rcu γl5←rcu]" as ">[γln3'↦rcu γl5←rcu]".
  { iDestruct (mono_list_idx_own_get (length Hγl5) with "Hγw5◯") as "IDX".
    { rewrite EQlenHγl5 Homol5 omo_append_w_write_op lookup_app_1_eq. done. }
    iCombine "γln3'↦rcu NIγln3' IDX BIγln3' eln5✓eVln5" as "RES".
    iDestruct (view_at_objective_iff _ V5 with "RES") as "RES".
    iDestruct (view_at_mono_2 _ V5 with "γl5←rcu") as "γl5←rcu"; [solve_lat|].
    iCombine "RES γl5←rcu ⊒iMli3''@V5" as "RES". rewrite -view_at_fupd.
    iApply (view_at_mono with "RES"); [done|].
    iIntros "((γln3'↦rcu & #NIγln3' & #IDX & #BIγln3' & #eln5✓eVln5) & γl5←rcu & #Seen)".

    iMod (rcu.(RcuPointsTo_mark) with "BIγln3' γln3'↦rcu γl5←rcu []") as "[γln3'↦rcu γl5←rcu]"; [solve_ndisj|done|..].
    { repeat iExists _. iFrame "NIγln3' IDX". iSplitR; [done|].
      iExists _. iFrame "Seen". iApply big_sepS_singleton.
      iExists (length El5). iSplitL; [|iPureIntro; set_solver-].
      iApply (OmoEq_get_from_Einfo with "eln5✓eVln5"). }

    rewrite (_: {[(node_aid ninfo3', length Hγl5 - 1)]} ∖ {[(node_aid ninfo3', length Hγl5 - 1)]} ∪ {[(node_aid ninfo3', length Hγl5)]}
              = {[(node_aid ninfo3', length Hγl5)]}); [|set_solver-]. iModIntro. iFrame. }
  iEval (rewrite view_at_objective_iff) in "γln3'↦rcu".
  iDestruct (rcu.(RcuPointsToSnap_get) (length (omo_write_op omol5)) with "γln3'↦rcu") as "#γln3'@last↦rcu".
  { rewrite -EQlenHγl5 lookup_app_1_eq. done. }

  iDestruct ("HLP5" with "[ILCEeln5 GL5●' Hγkg5' Hγw5' PBγl5 γln3'↪γp γln3'↦rcu γl5←rcu]") as "HLP5".
  { iIntros (??). rewrite HSidxn3' in H. inversion H. subst γl'. clear H.
    repeat iExists _. iFrame "NIγln3' NIγl5 eln5✓eVln5 eln5↪γwm Hγw5' PBγl5 γln3'↦rcu".
    rewrite app_length /= Nat.add_sub. iFrame "γl5←rcu".
    iSplitR; [done|]. rewrite eVln5EV. iSplitR; [done|]. simpl. iFrame "γln3'↪γp".
    iSplitR; [rewrite Homol5 omo_append_w_write_op last_snoc; done|].
    iSplitR; [rewrite last_snoc; done|]. iSplitR.
    - iPureIntro. rewrite last_snoc. split; [|done].
      rewrite Homol5 omo_append_w_write_op !app_length /=. lia.
    - rewrite EQkeyninfo3'.
      rewrite (_: Zseq keyv (ninfo5.(node_key) - 1) = keyv :: Zseq (keyv + 1) (ninfo5.(node_key) - 1)); last first.
      { rewrite (Zseq_split keyv keyv (ninfo5.(node_key) - 1)); try lia.
        rewrite {1}/Zseq (_: Z.to_nat (keyv - keyv + 1) = 1); [|lia]. done. }

      simpl. iSplitR "ILCEeln5".
      + iExists GL5'',false,V5. iSplitL; last first.
        { iPureIntro. rewrite decide_True; [|done]. subst GL5''.
          rewrite !app_length fmap_app last_snoc /=. split_and!; try done; lia. }
        repeat iExists _. iFrame "keyv↪γ GL5●' Hγkg5'". iPureIntro. rewrite last_snoc. done.
      + iApply (big_sepL_impl with "ILCEeln5"). iModIntro.
        iIntros (idx k Hk) "H".
        iDestruct "H" as (GL bk Vk) "[H (%LASTGL & %LeVkV5 & ->)]".
        iExists GL,false,Vk. iFrame "H". iPureIntro.
        rewrite decide_False; [done|]. rewrite /Zseq list_lookup_fmap in Hk.
        destruct (seq 0 (Z.to_nat (ninfo5.(node_key) - 1 - (keyv + 1) + 1)) !! idx) eqn:Hidx; [|done]. (* FIXME: use lookup_Zseq_Some *)
        inversion Hk. lia. }

  iMod (mono_list_auth_own_into_pown with "Hγgl5") as "#Hγgl5".

  iAssert (PerKeyOmoInv γkn γr kN5)%I with "[HkN5 GL5● Hγkg5 Mkeyv● OEI5 CESB5]" as "HkN5".
  { rewrite -{2}(insert_delete kN5 keyv (γkeyv, γskeyv, γkeyvo, γkeyvg)); [|done].
    iApply big_sepM_insert; [by rewrite lookup_delete|]. iFrame "HkN5".
    repeat iExists _. iFrame "GL5● keyv↪γ OEI5".

    iDestruct (OmoSnapOmo_get with "Mkeyv●") as "#Mkeyv◯".
    iDestruct (OmoUB_singleton with "opId✓eVop") as "#UBopId".
    iDestruct (OmoUB_into_gen _ _ _ _ _ _ _ _ (wr_event (length omok5))
      with "Mkeyv● UBopId") as %UBopId.
    { rewrite lookup_omo_wr_event omo_append_w_write_op omo_write_op_length.
      rewrite lookup_app_1_eq. done. }

    rewrite fmap_app /=. iFrame "Mkeyv●". iSplitR; [iPureIntro; done|].
    iSplitR; last iSplitL.
    - iPureIntro. intros e. split.
      + intros eIN. rewrite elem_of_union elem_of_singleton in eIN.
        destruct eIN as [eIN | ->].
        * apply COND_ES5 in eIN. rewrite lookup_lt_is_Some in eIN.
          rewrite lookup_lt_is_Some app_length /=. lia.
        * rewrite lookup_lt_is_Some app_length /=. lia.
      + intros He. rewrite lookup_lt_is_Some app_length /= in He.
        destruct (decide (e = length Ek5)) as [->|NEQe].
        * set_solver-.
        * have He' : is_Some (Ek5 !! e) by rewrite lookup_lt_is_Some; lia.
          rewrite -COND_ES5 in He'. clear -He'. set_solver.
    - iApply big_sepL_snoc. iFrame "CESB5".
      repeat iExists _. iFrame "GL5◯ Hγkg5". iSplitL; [iPureIntro; done|]. iSplitL.
      + iIntros (i j li lj) "(%Hli & %Hlj & %LTij)".
        destruct i; [|done]. destruct j; [|done]. lia.
      + iApply big_sepL_singleton.
        rewrite (take_ge GL5 (length GL5)); [|done].
        iApply big_sepL_forall. iIntros (idx gst Hgst).
        destruct (decide (idx = length GL5 - 1)) as [->|NEQidx].
        * rewrite -EQgenninfo3' GL5genk3 in Hgst. inversion Hgst. subst gst. clear Hgst.
          iExists γkeyvgl, (true, Vstk3), _. iFrame "Hγgl5". iSplit; [done|].
          iApply big_sepL_forall. iIntros (idx li Hli).
          destruct (decide (idx = length links5 - 1)) as [->|NEQ].
          -- rewrite last_lookup' in LASTlink5.
             rewrite LASTlink5 in Hli. inversion Hli. subst li. clear Hli. done.
          -- apply lookup_lt_Some in Hli as LTidx.
             iDestruct ("SBlinks5" $! idx (length links5 - 1)%nat with "[]") as "H".
             { iPureIntro. rewrite last_lookup' in LASTlink5. split_and!; try done. lia. }
             iApply (ShadowedBy_trans with "H"); done.
        * iDestruct (big_sepL_lookup with "BIGlinks5") as "BIG".
          { rewrite last_lookup in LASTlink5. exact LASTlink5. }
          iDestruct (big_sepL_lookup _ _ idx with "BIG") as "H".
          { apply lookup_lt_Some in Hgst as LTidx. rewrite lookup_take; [|lia].
            eapply prefix_lookup_inv; [exact Hgst| |done].
            rewrite lookup_lt_is_Some. lia. }
          iDestruct "H" as (???) "(H1 & H2 & H3)". repeat iExists _. iFrame "H1 H2".
          iApply (big_sepL_impl with "H3"). iModIntro. iIntros (???) "SB".
          iApply (ShadowedBy_trans with "SB"); done.
    - iIntros (e eidx Heidx). subst omok5'.
      rewrite lookup_omo_before_append_w in Heidx.
      destruct (decide (eidx = wr_event (length omok5))) as [->|NEQ].
      + rewrite lookup_omo_wr_event omo_append_w_write_op in Heidx.
        rewrite omo_write_op_length lookup_app_1_eq in Heidx.
        inversion Heidx. subst e.
        iExists γkg5,(false,V5),[li5],li5. iFrame "Hγkg5◯".

        iDestruct (mono_list_idx_own_get (length omok5) with "GL5''◯") as "IDX".
        { rewrite EQlenST5 lookup_app_1_eq. done. }
        iFrame "IDX OE_opId_li5". iPureIntro. rewrite elem_of_list_lookup. exists 0. done.
      + iApply "OEC5". iPureIntro. done. }

  iAssert (⌜ ninfoh.(node_key) = lb ⌝)%I with "[-]" as %EQkeyninfohlb.
  { iDestruct "SInv5" as (????) "(Iγh' & NIγh' & _ & (_ & _ & %EQkey & _))".
    iDestruct (InitNode_agree with "Iγh Iγh'") as %<-. iClear "Iγh'".
    iDestruct (NodeInfo_agree_1 with "NIγh NIγh'") as %<-. done. }

  iAssert (⌜ ninfo5.(base_view) ⊑ V5 ⌝)%I with "[-]" as %Le.
  { iDestruct (big_sepL_lookup with "Linkl5") as "H"; [exact Eqgenl5|].
    iDestruct "H" as (??????) "(EINFO & _ & [%EV _] & _ & el5↪γwm' & NI & _ & _ & _ & [%Le _] & _)".
    iDestruct (OmoEinfo_agree with "el5✓eVl5 EINFO") as %<-. iClear "EINFO".
    rewrite eVl5EV in EV. inversion EV. subst node' tval Vm. clear EV.
    iDestruct (ghost_map_elem_agree with "el5↪γwm el5↪γwm'") as %<-. iClear "el5↪γwm'".
    iDestruct (NodeInfo_agree_1 with "NIγl5 NI") as %<-. iClear "NI".
    iPureIntro. solve_lat. }

  iDestruct (big_sepS_delete_2 with "[Ml5● Hγw5 HMwr5] Hnodes5") as "Hnodes5".
  { repeat iExists _. iFrame "Ml5● RESl5@ninfo3' NIγln3' HMwr5 Hγw5". iSplitR; last iSplitR; last iSplitR.
    - iPureIntro. intros e. rewrite dom_insert_L Homol5 omo_append_w_write_op.
      rewrite elem_of_union elem_of_singleton elem_of_app elem_of_list_singleton. split.
      + intros [-> | eIN]; [by right|]. left. by rewrite VALdomMwr5 in eIN.
      + intros [eIN | ->]; [|by left]. right. by rewrite -VALdomMwr5 in eIN.
    - iPureIntro. split; done.
    - rewrite (@decide_True _ (ninfo3'.(node_key) ≠ ub)); [|lia].
      rewrite Homol5 omo_append_w_write_op. iApply big_sepL_snoc. iFrame "Linkl5".
      repeat iExists _. rewrite EQkeyninfo3'. iFrame "eln5✓eVln5 eln5↪γwm li5↦ₗγl5 NIγl5 ICEeln5 γln3'@last↦rcu".
      iSplitR. { iApply (OmoEview_mono_obj with "⊒iMli3''@V5"); set_solver-. }
      rewrite eVln5EV. iSplitR; [iPureIntro; split; [done|]; by right|].
      iSplitR; last iSplitR; last iSplitR.
      + rewrite -omo_write_op_length (_: length omol5 = S (length omol5 - 1)); [|lia].
        repeat iExists _. iFrame "el5✓eVl5". rewrite eVl5EV. iSplitL; [|done].
        iDestruct (mono_list_idx_own_get (length omol5 - 1) with "Hγw5◯") as "IDX"; [|iFrame "IDX"].
        rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in Eqgenl5.
      + iPureIntro. done.
      + iPureIntro. split; [done|]. lia.
      + rewrite (@decide_False _ (keyv = lb)); [|lia].
        iExists V5. iSplitL; [|iPureIntro; done].
        repeat iExists _. iFrame "keyv↪γ Hγkg5◯".
        iDestruct (mono_list_idx_own_get (length GL5) with "GL5''◯") as "IDX"; [by rewrite lookup_app_1_eq|].
        rewrite EQgenninfo3' Nat.sub_add; [|lia].
        iFrame "IDX". iPureIntro. rewrite elem_of_list_lookup. exists 0. done.
    - repeat iExists _. iFrame "eln5✓eVln5".
      rewrite Homol5 omo_append_w_write_op last_snoc eVln5EV. iSplitR; [done|]. simpl.
      iExists _. iFrame "Iγh". iIntros (EQ). subst γh.
      iDestruct (NodeInfo_agree_1 with "NIγh NIγln3'") as %<-. lia. }

  iMod ("Hclose" with "[Hγr5 Hγkn5 Hγp5 Hγni5 Hγag5 HLP5 HkN5 Hnodes5 SND5]") as "_".
  { repeat iExists _. iFrame "Hγg Hγr5 Hγkn5 Hγp5 Hγni5 Hγag5 HLP5 HkN5 Hnodes5 SInv5 SND5".
    iPureIntro. done. }

  (* Now, we perform physical deletion and return `true` *)
  iModIntro. wp_pure _ credit:"£". wp_pures. rewrite shift_0. wp_bind (casʳᵃ(_,_,_))%E.

  (* Inv access 6 *)
  Local Opaque HarrisInternalInv.
  iInv "HInv" as "H" "Hclose".
  Local Transparent HarrisInternalInv.
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (γkn6 γr6 γp6 γni6 γag6 lb6 ub6 γrdom6 lrdom6 kN6 LP6 LPN6 NI6 Mag6) "(Hγg' & Hγr6 &
    Hγkn6 & Hγp6 & Hγni6 & Hγag6 & HkN6 & Hnodes6 & HLP6 & #SInv6 & SND6 & (%VALdom6 & %VALLP6 & %SubLPN6NG6))".
  iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
  destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".
  iDestruct (LP_basic_info_get with "Hγr6 Hnodes6 HLP6 SInv6") as "#LPBI6".

  iDestruct "NIγln3" as (γln3 ninfo3) "(NIγln3 & ⊒Mγln3 & (%EQlocninfo3 & %EQaidninfo3 & %LTninfo3keyv))".
  iDestruct (ReachableInv_NodeInfo with "Hγr6 NIγln3") as %γln3NI6.
  iDestruct (big_sepS_delete with "Hnodes6") as "[H Hnodes6]"; [exact γln3NI6|].
  iDestruct "H" as (? γls6 El6 omol6 mol6 ninfo6 Mwr6) "(Ml6● & HMwr6 & %VALdomMwr6 & #NIγln30 &
    [%EQlocninfo30 %CONDkeyninfo3] & Hγw6 & #RESl6@ninfo3 & #Linkl6 & Lastl6)".
  iDestruct (NodeInfo_agree_1 with "NIγln3 NIγln30") as %<-. iClear "NIγln30".
  rewrite EQlocninfo3 in EQlocninfo30. subst node.
  iDestruct (OmoAuth_Linearizable with "Ml6●") as %OMO_GOODl6.
  iDestruct (OmoSnapOmo_get with "Ml6●") as "#Ml6◯".
  iDestruct (OmoAuth_omo_nonempty with "Ml6●") as %Nomol6.
  have NZomol6 : length omol6 ≠ 0 by destruct omol6.
  iPoseProof "RESl6@ninfo3" as "(_ & _ & _ & _ & BIγln3)".

  (* Collect observation from Guard *)
  iAssert (|={_}=> rcu.(Guard) γrdom γrg g rlV ∗
    ∃ Mn3, SeenEdges γln3 Mn3 ∗
      if decide (rlV !! ninfo3.(node_aid) = None)
      then emp
      else ∃ n e,
        ⎡mono_list_idx_own ninfo3.(node_γw) n e⎤ ∗
        ⌜ rlV !! ninfo3.(node_aid) = Some n ∧ e ∈ Mn3 ⌝)%I
    with "[G]" as ">[G (%& #⊒Mn3 & #COND_Mn3)]".
  { destruct (rlV !! ninfo3.(node_aid)) as [n|] eqn:HrlV; last first.
    { iModIntro. iFrame "G". iExists _. iFrame "⊒Mγln3". }

    iMod (rcu.(Guard_seen_linked) with "G BIγln3") as "[G #>H]"; [solve_ndisj|done|].
    iDestruct "H" as (???) "(NI & %EQaid & IDX & ⊒e)".
    iDestruct (NodeInfo_agree_2 with "NIγln3 NI") as %[<- <-]; [done|].
    clear EQaid. iClear "NI".
    iDestruct (SeenEdges_union with "⊒Mγln3 ⊒e") as "⊒Mn3".

    iModIntro. iFrame "G". iExists _. iFrame "⊒Mn3". simpl.
    repeat iExists _. iFrame "IDX". iPureIntro. split; [done|]. set_solver-. }

  iMod (rcu.(Guard_acc) with "GBInode3 G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V5') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V5") as (V5'') "(#⊒V5'' & %LeV5V5'' & RES)".
  iEval (rewrite view_at_later) in "RES".
  iDestruct "RES" as (??) "(>NI & >%EQaid & _ & >omol6↦ & >ro↦ & >dom↦)".
  iEval (rewrite view_at_objective_iff) in "NI".
  iDestruct (NodeInfo_agree_2 with "NIγln3 NI") as %[<- <-]; [by rewrite EQaid EQaidninfo3|].
  clear EQaid. iClear "NI".

  iDestruct "⊒Mn3" as (iMn3) "[⊒iMn3 COND_iMn3]".
  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅
    with "[$Ml6● $omol6↦ $⊒iMn3 $⊒V5'']"); try done; [solve_ndisj|].
  iIntros (b6 el6 genl6 vl6 Vl6 V6 mol6' omol6' eVl6 eVln6)
    "(Pures & _ & #el6✓eVl6 & #eln6✓eVln6 & Ml6● & #⊒V6 & #⊒iMn3'@V6 & omol6↦ & CASE)".
  iDestruct "Pures" as %(Eqgenl6 & eVl6EV & LeV5''V6).

  iMod ("RESreturn" with "[omol6↦ ro↦ dom↦]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omol6↦ ro↦ dom↦] ⊒V6").
    have ? : V5' ⊔ V5'' ⊑ V6 ⊔ V5' by solve_lat.
    have ? : (V5' ⊔ V5'') ⊔ V6 = V6 ⊔ V5' by solve_lat.
    repeat iExists _. iFrame "NIγln3 HistInv omol6↦ ro↦ dom↦". done. }
  iModIntro.

  iDestruct "CASE" as "[(Pures & _) | [Pures Vw6]]".
  { (* CAS failed *)
    iDestruct "Pures" as %(-> & NEqvl6 & -> & Homol6 & eVln6EV & eVln6SYNC).
    iDestruct (big_sepS_delete_2 with "[Ml6● HMwr6 Hγw6 Lastl6] Hnodes6") as "Hnodes6".
    { repeat iExists _. iFrame "Ml6● NIγln3 RESl6@ninfo3 HMwr6".
      rewrite Homol6 omo_insert_r_write_op (@decide_True _ (ninfo3.(node_key) ≠ ub)); [|lia].
      iFrame "Hγw6 Linkl6 Lastl6". iPureIntro. done. }

    iMod ("Hclose" with "[Hγr6 Hγkn6 Hγp6 Hγni6 Hγag6 HLP6 HkN6 Hnodes6 SND6]") as "_".
    { repeat iExists _. iFrame "Hγg Hγr6 Hγkn6 Hγp6 Hγni6 Hγag6 HLP6 HkN6 Hnodes6 SInv6 SND6".
      iPureIntro. done. }

    (* Deactivate guard and finish operation *)
    iModIntro. wp_if. wp_let.
    wp_apply (rcu.(guard_deactivate_spec) with "IRD [$G]").
    iIntros "G". wp_pures. iApply ("HΦ" with "G"). }

  (* CAS success *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "Vw6" as (Vw6 (Eqmol6 & Homol6 & eVln6EV & eVln6SYNC & LeVl6V6 &
    NEqVl6V6 & NLeV6Vl6 & NEqV5''V6 & ->)) "_".

  iEval (rewrite decide_True; [|lia]) in "Linkl6".
  iDestruct (big_sepL_lookup with "Linkl6") as "H"; [exact Eqgenl6|].
  iDestruct "H" as (???? γn6 ninfo6) "(EINFO & _ & [%EV _] & _ & el6↪γwm & NIγn6 & %EQlocninfon6 &
    ninfo6↦rcu & _ & [%Leninfo6Vl6 %LTkeyninfo3ninfo6] & _)".
  iDestruct (OmoEinfo_agree with "el6✓eVl6 EINFO") as %<-. iClear "EINFO".
  rewrite eVl6EV in EV. inversion EV. subst node' tval Vm. clear EV.
  rename H0 into EQlocninfo6. rewrite -EQlocninfo6.

  iAssert (rcu.(RcuBlockInfo) γrdom node3' ninfo6.(node_aid) (harris_node_rtype γr γni γag lrdom))%I
    with "[-]" as "#BIγn6".
  { iDestruct (ReachableInv_NodeInfo with "Hγr6 NIγn6") as %γn6NI6.
    destruct (decide (γn6 = γln3)) as [->|NEQγn6].
    { iDestruct (NodeInfo_agree_1 with "NIγln3 NIγn6") as %<-. lia. }
    iDestruct (big_sepS_elem_of _ _ γn6 with "Hnodes6") as "H"; [set_solver +γn6NI6 NEQγn6|].
    iDestruct "H" as (???????) "(_ & _ & _ & NI & [%EQloc _] & _ & RES & _)".
    iDestruct (NodeInfo_agree_1 with "NIγn6 NI") as %<-. iClear "NI".
    rewrite -EQlocninfo6 in EQloc. subst node.
    iDestruct "RES" as "(_ & _ & _ & _ & BI)". rewrite -EQlocninfo6.
    iDestruct (view_at_mono_2 _ V6 with "BI") as "BI'"; [solve_lat|].
    iDestruct (view_at_elim with "⊒V6 BI'") as "$". }

  (* To use ABA freedom (node that we've just read is exactly the same node that we've visited during traversal),
     we protect this node and use `GuardedBlockInfo_agree` rule *)
  iAssert (⌜ rlV !! a3 ⊑ Some (length omol6 - 1) ⌝)%I with "[-]" as %HrlVninfo3.
  { rewrite -EQaidninfo3. destruct (rlV !! ninfo3.(node_aid)) as [n|] eqn:Hn; [|iPureIntro; done].
    iAssert (⌜ n ≤ (length omol6 - 1) ⌝)%I with "[-]" as %LE; [|iPureIntro; done].
    iSimpl in "COND_Mn3". iDestruct "COND_Mn3" as (??) "[IDX [%EQ %eIN]]".
    inversion EQ. subst n0. clear EQ.
    iDestruct (mono_list_auth_idx_lookup with "Hγw6 IDX") as %He.
    apply lookup_lt_Some in He. rewrite -omo_write_op_length in He. iPureIntro. lia. }
  iEval (rewrite EQaidninfo3) in "ninfo6↦rcu".
  iMod (rcu.(Guard_protect_RcuPointsTo) with "IRD G GBInode3 ninfo6↦rcu BIγn6") as "H"; [solve_ndisj|done|].
  iDestruct "H" as "[G #GBIγn6]".
  iDestruct (rcu.(GuardedBlockInfo_agree) with "GBInode3' GBIγn6") as %EQ.
  iDestruct (NodeInfo_agree_2 with "NIγln3' NIγn6") as %[<- <-]; [by rewrite -EQ EQaidninfo3'|].
  clear EQ EQlocninfo6. rename LTkeyninfo3ninfo6 into LTkeyninfo3ninfo3'.

  (* Prove that `γln3` is in the latest path LP6 *)
  iDestruct "Lastl6" as (????) "(#elf✓eVlf & [%LASTelf %eVlfEV] & γln3↪γp)".
  rewrite last_lookup' -omo_write_op_length in LASTelf.
  rewrite Eqgenl6 in LASTelf. inversion LASTelf. subst elf. clear LASTelf.
  iDestruct (OmoEinfo_agree with "el6✓eVl6 elf✓eVlf") as %<-. iClear "elf✓eVlf".
  rewrite eVl6EV in eVlfEV. inversion eVlfEV. subst oloc tval. clear eVlfEV. simpl.
  iDestruct (ghost_map_lookup with "Hγp6 γln3↪γp") as %γln3LPN6.
  apply lookup_gset_to_gmap_Some in γln3LPN6 as [γln3LP6%VALLP6 _].
  apply elem_of_list_lookup in γln3LP6 as [idxn3 LP6idxn3].

  (* Prove that `γln3' (= li3.(node))` is the immediate successor of `γln3` in LP6 *)
  iAssert (⌜ LP6 !! (S idxn3) = Some li3.(node) ⌝)%I with "[-]" as %LP6Sidxn3.
  { destruct (le_lt_dec (length LP6) (S idxn3)) as [LE|LT].
    { apply lookup_lt_Some in LP6idxn3 as LTidxn3.
      rewrite (_: idxn3 = length LP6 - 1) in LP6idxn3; [|lia].
      iDestruct "SInv6" as (????) "(_ & _ & NIγt & (_ & %LAST & _ & %EQkey))".
      rewrite last_lookup' LP6idxn3 in LAST. inversion LAST. subst γt. clear LAST.
      iDestruct (NodeInfo_agree_1 with "NIγln3 NIγt") as %<-. lia. }
    rewrite -lookup_lt_is_Some in LT. destruct LT as [γl6 Hγl6].
    iDestruct (big_sepL_lookup with "HLP6") as "H"; [exact LP6idxn3|].
    iDestruct ("H" $! γl6 with "[]") as "H"; [rewrite (_: S idxn3 = idxn3 + 1) in Hγl6; [done|lia]|].

    iDestruct "H" as (? ninfo6 ????????) "(#NIγln3a & #NIγl6 & [%EQlocninfo6 _] & #elf✓eVlf &
      %eVlfEV & #elf↪γwm & _ & Hγw6' & %LASTelf & _)".
    iDestruct (NodeInfo_agree_1 with "NIγln3 NIγln3a") as %<-. iClear "NIγln3a".
    iDestruct (mono_list_auth_own_agree with "Hγw6 Hγw6'") as %[_ <-].
    rewrite last_lookup' -omo_write_op_length in LASTelf.
    rewrite Eqgenl6 in LASTelf. inversion LASTelf. subst elf. clear LASTelf.
    iDestruct (OmoEinfo_agree with "el6✓eVl6 elf✓eVlf") as %<-.
    rewrite eVl6EV in eVlfEV. inversion eVlfEV. subst node' tval Vm. clear eVlfEV.
    iDestruct (ghost_map_elem_agree with "el6↪γwm elf↪γwm") as %<-. iClear "elf↪γwm".
    rename H0 into EQlocninfo6. iPureIntro. done. }

  (* Prove that `γl5` is the immediate successor of `γln3'` in LP6 *)
  iDestruct (ReachableInv_NodeInfo with "Hγr6 NIγln3'") as %γln3'NI6.
  iAssert (⌜ LP6 !! (S (S idxn3)) = Some γl5 ⌝)%I with "[-]" as %LP6SSidxn3.
  { destruct (le_lt_dec (length LP6) (S (S idxn3))) as [LE|LT].
    { apply lookup_lt_Some in LP6Sidxn3 as LTSidxn3.
      rewrite (_: S idxn3 = length LP6 - 1) in LP6Sidxn3; [|lia].
      iDestruct "SInv6" as (????) "(_ & _ & NIγt & (_ & %LAST & _ & %EQkey))".
      rewrite last_lookup' LP6Sidxn3 in LAST. inversion LAST. subst γt. clear LAST.
      iDestruct (NodeInfo_agree_1 with "NIγln3' NIγt") as %<-. lia. }
    rewrite -lookup_lt_is_Some in LT. destruct LT as [γl6 Hγl6].
    iDestruct (big_sepL_lookup with "HLP6") as "H"; [exact LP6Sidxn3|].
    iDestruct ("H" $! γl6 with "[]") as "H"; [rewrite (_: S (S idxn3) = S idxn3 + 1) in Hγl6; [done|lia]|].

    iDestruct "H" as (? ninfo6 ????????) "(#NIγln3'a & #NIγl6 & [%EQlocninfo6 _] & #elf✓eVlf &
      %eVlfEV & #elf↪γwm & _ & Hγw & %LASTelf & _)".
    iDestruct (NodeInfo_agree_1 with "NIγln3' NIγln3'a") as %<-. iClear "NIγln3'a".

    destruct (decide (li3.(node) = γln3)) as [<-|NEQγln3'γln3].
    { iDestruct (NodeInfo_agree_1 with "NIγln3 NIγln3'") as %<-. lia. }
    iDestruct (big_sepS_elem_of _ _ li3.(node) with "Hnodes6") as "H"; [set_solver +γln3'NI6 NEQγln3'γln3|].
    iDestruct "H" as (???????) "(_ & _ & _ & NI & [%EQloc _] & Hγw' & _ & #Link & _)".
    iDestruct (NodeInfo_agree_1 with "NIγln3' NI") as %<-. iClear "NI".
    rewrite EQlocninfo3' in EQloc. subst node.
    iDestruct (mono_list_auth_own_agree with "Hγw Hγw'") as %[_ ->].

    (* Use the fact that the marked edge we've just written is still the latest edge *)
    iDestruct (mono_list_idx_own_get (length omol5) with "Hγw5◯") as "IDX".
    { rewrite Homol5 omo_append_w_write_op omo_write_op_length lookup_app_1_eq. done. }
    iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Heln5.
    iDestruct (logical_deletion_last_message with "Hγw Link eln5✓eVln5") as %LASTesl.
    { rewrite elem_of_list_lookup. by eexists. } { rewrite eVln5EV. done. } { lia. }

    rewrite LASTesl in LASTelf. inversion LASTelf. subst elf. clear LASTelf.
    iDestruct (ghost_map_elem_agree with "eln5↪γwm elf↪γwm") as %<-. done. }

  iDestruct (OmoLt_get_append_w _ _ _ _ _ _ (length El6) with "[Ml6●] el6✓eVl6") as "#el6<eln6".
  { rewrite -lookup_omo_wr_event in Eqgenl6. eapply lookup_omo_event_valid in Eqgenl6; [|done].
    unfold not. intros. subst el6. rewrite lookup_lt_is_Some in Eqgenl6. lia. }
  { rewrite Homol6. iFrame. }
  iPoseProof "NIγln3" as "(_ & _ & Tγln3)".
  iDestruct (ShadowedBy_overwrite with "Tγln3 el6<eln6") as "#el6←eln6".
  iMod (ghost_map_insert_persist (length El6) γl5 with "HMwr6") as "[HMwr6 #eln6↪γwm]".
  { rewrite -not_elem_of_dom. unfold not. intros IN. rewrite VALdomMwr6 in IN.
    rewrite elem_of_list_lookup in IN. destruct IN as [i Hi].
    rewrite -lookup_omo_wr_event in Hi.
    eapply lookup_omo_event_valid in Hi as H; [|done].
    rewrite lookup_lt_is_Some in H. lia. }

  iMod (physical_deletion_LP_update with "⊒V6 IRD HkN6 HLP6 SInv6 Hnodes6 Hγr6 Hγp6 Hγkn6 LPBI6 [] NIγln3 Hγw6
    Linkl6 eln6↪γwm el6←eln6 el6✓eVl6 eln6✓eVln6 el6<eln6 [] NIγl5") as (LPN6') "(HkN6 & HLP6' & BIG_Perm &
    #SInv6' & Hnodes6 & Hγr6 & Hγp6 & Hγkn6 & Hγw6 & #γln3@last↦rcu & #eln6↦ₗγl5 & #ICEkeyv6 & #BIG_ICE & [%VALLP6' %SubLPN6'LPN6])".
  { done. } { done. } { done. } { solve_ndisj. } { done. } { done. } { done. } { lia. }
  { rewrite last_lookup' -omo_write_op_length. done. } { eexists. rewrite eVl6EV. done. } { rewrite eVln6EV. done. }
  { solve_lat. } { solve_lat. } { done. } { lia. }
  { rewrite (_: drop (S idxn3) (take (S (S idxn3)) LP6) = [li3.(node)]); last first.
    { erewrite drop_S; last first.
      { rewrite lookup_take_Some. split; [done|]. lia. }
      rewrite drop_ge; [done|]. rewrite take_length. lia. }
    iApply big_sepL_singleton. repeat iExists _. iFrame "NIγln3' Hγw5◯ eln5✓eVln5".
    iPureIntro. rewrite eVln5EV Homol5 omo_append_w_write_op last_snoc. split_and!; try done. solve_lat. }
  { iExists _. iFrame "⊒iMn3'@V6". iApply view_at_objective_iff.
    iApply big_sepS_singleton. iExists (length El6). iSplitL; [|iPureIntro; set_solver-].
    iApply (OmoEq_get_from_Einfo with "eln6✓eVln6"). }

  (* Close the invariant *)
  iDestruct (mono_list_lb_own_get with "Hγw6") as "#Hγw6◯".
  iDestruct (big_sepS_delete_2 with "[Ml6● Hγw6 γln3↪γp HMwr6] Hnodes6") as "Hnodes6".
  { repeat iExists _. iFrame "Ml6● NIγln3 RESl6@ninfo3 HMwr6".
    rewrite Homol6 omo_append_w_write_op. iFrame "Hγw6". iSplitR; last iSplitR; last iSplitR.
    - iPureIntro. intros. rewrite dom_insert_L elem_of_union elem_of_singleton.
      rewrite elem_of_app elem_of_list_singleton. split.
      + intros [-> | eIN]; [by right|]. left. by rewrite VALdomMwr6 in eIN.
      + intros [eIN | ->]; [|by left]. right. by rewrite -VALdomMwr6 in eIN.
    - iPureIntro. split_and!; try done.
    - rewrite (@decide_True _ (ninfo3.(node_key) ≠ ub)); [|lia].
      iApply big_sepL_snoc. iFrame "Linkl6".
      repeat iExists _. iFrame "eln6✓eVln6 NIγl5 eln6↪γwm BIG_ICE eln6↦ₗγl5 γln3@last↦rcu". iSplit.
      { iDestruct (view_at_mono_2 _ V6 with "⊒iMn3'@V6") as "Seen"; [solve_lat|].
        iApply (OmoEview_mono_obj with "Seen"); set_solver-. }
      iSplit. { iPureIntro; rewrite eVln6EV; split; [done|]; by left. }

      rewrite {2}(_: length (omo_write_op omol6) = S (length (omo_write_op omol6) - 1));
        [|by rewrite -omo_write_op_length; lia]. iSplit.
      { rewrite -!omo_write_op_length.
        iDestruct (mono_list_idx_own_get (length omol6 - 1)%nat with "Hγw6◯") as "IDX".
        { rewrite lookup_app_l; [done|]. apply lookup_lt_Some in Eqgenl6. done. }
        repeat iExists _. iFrame "IDX el6✓eVl6". iPureIntro. rewrite eVl6EV. done. }

      iSplit; [done|]. iSplitR. { iPureIntro. split; [|lia]. solve_lat. }
      destruct (decide (ninfo3.(node_key) = lb)) as [EQkeyninfo3lb|NEQkeyninfo3lb]; [done|]. simpl.
      iDestruct (big_sepL_lookup with "Linkl6") as "H"; [exact Eqgenl6|].
      iDestruct "H" as (??????) "(EINFO & _ & [%EV _] & _ & _ & _ & _ & _ & _ & _ & CASE & _)".
      iDestruct (OmoEinfo_agree with "el6✓eVl6 EINFO") as %<-. iClear "EINFO".
      rewrite eVl6EV in EV. inversion EV. subst node' tval Vm. clear EV.
      rewrite (@decide_False _ (ninfo3.(node_key) = lb)); [|lia]. iDestruct "CASE" as (?) "[ICE %LeVVl6]".
      iDestruct "ICEkeyv6" as (?) "ICEkeyv6".
      iDestruct (IsCE_agree with "ICEkeyv6 ICE") as %->.
      repeat iExists _. iFrame "ICEkeyv6". iPureIntro. solve_lat.
    - repeat iExists _. iFrame "eln6✓eVln6".
      rewrite last_snoc eVln6EV. iSplitR; [done|]. simpl. iFrame "γln3↪γp". }

  iMod ("Hclose" with "[Hγr6 Hγkn6 Hγp6 Hγni6 Hγag6 HLP6' HkN6 Hnodes6 SND6]") as "_".
  { repeat iExists _. iFrame "Hγg Hγr6 Hγkn6 Hγp6 Hγni6 Hγag6 HLP6' HkN6 Hnodes6 SInv6' SND6".
    iPureIntro. split_and!; try done. set_solver +SubLPN6'LPN6 SubLPN6NG6. }

  (* Retire the node *)
  iModIntro. wp_if.
  rewrite (_: drop (S idxn3) (take (S (S idxn3)) LP6) = [li3.(node)]); last first.
  { erewrite drop_S; last first.
    { rewrite lookup_take_Some. split; [done|]. lia. }
    rewrite drop_ge; [done|]. rewrite take_length. lia. }
  iEval (rewrite big_sepL_singleton) in "BIG_Perm".
  iDestruct "BIG_Perm" as (?) "[NI Perm]".
  iDestruct (NodeInfo_agree_1 with "NIγln3' NI") as %<-. iClear "NI".
  iEval (rewrite EQlocninfo3') in "BIγln3'".
  iDestruct (view_at_mono_2 _ V3 with "BIγln3'") as "BIγln3'a"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V3 BIγln3'a") as "BIγln3'b".
  wp_apply (rcu.(rcu_domain_retire_spec) with "IRD BIγln3'b [$Perm]"); [done|].
  iIntros "_". wp_seq. wp_let.

  (* Deactivate the guard and finish the operation *)
  wp_apply (rcu.(guard_deactivate_spec) with "IRD [$G]").
  iIntros "G". wp_pures. iApply ("HΦ" with "G").
Qed.

End Harris_delete.
