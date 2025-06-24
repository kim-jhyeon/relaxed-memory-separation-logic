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

Section Harris_insert.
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

Lemma harris_insert_spec (hfind : val) :
  harris_find_spec_strong' N rcuN rcu hfind →
  @harris_insert_spec' _ N _ _ (code_harris_operations_rcu.harris_insert rcu hfind) Key (SeenKey rcuN rcu N) rcu.
Proof.
  intros hfind_spec. rewrite /harris_insert_spec'. intros.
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

  iIntros "_". destruct b3.
  { (* Found `keyv`. Commit `Lookup true` *)
    wp_apply wp_fupd. wp_pures.
    iDestruct "Hb3" as (ninfo3') "(#NIninfo3' & #⊒Mli3 & (%EQlocninfo3' & %EQaidninfo3' & %EQkeyninfo3' &
      %EQgenninfo3' & %Leninfo3'V3) & #NIninfo3)".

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
    iDestruct "H" as (???? Ek4 omok4 ES4 GL4) "(-> & #keyv↪γ' & Mkeyv● & OEI4 & %COND_ES4 &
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
    set eVop := mkOmoEvent (spec_harris_rcu.Lookup true) V3 M'.

    iDestruct (OmoAuth_OmoSnapStates with "Mkeyv● STk3◯") as %[LEomok3 LEstlistk3].
    iMod (OmoAuth_insert_ro_gen_no_Token with "Mkeyv● ⊒M@V3 []")
      as "(Mkeyv● & #⊒M'@V3 & _ & #opId✓eVop & RCOMMIT)".
    { have ? : omo.step opId eVop (true, Vstk3) (true, Vstk3).
      { apply per_key_step_Lookup; try done. }
      iPureIntro. split_and!; try done.
      - eapply prefix_lookup_Some; try done.
      - rewrite /OmoUBgen. intros.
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

    iModIntro. iApply "HΦ". iFrame "G". }

  (* Couldn't find `keyv` from the list. Continue insertion *)
  iDestruct "Hb3" as (γln3 γln3' ninfo3 ninfo3') "(#NIγln3 & #NIγln3' & #⊒Mγln3 & #⊒Mγln3'@V3 &
    (%EQlocninfo3 & %EQlocninfo3' & %EQaidninfo3 & %EQaidninfo3' & [%LTninfo3keyv %LTkeyvninfo3'] & %Leninfo3V3 & %Leninfo3'V3))".

  wp_seq. wp_if. wp_apply wp_new; [done|lia|done|].
  iIntros (node3'') "([†node3''|%] & node3''↦ & _)"; [|lia].
  rewrite !own_loc_na_vec_cons shift_lblock_assoc /=.
  iDestruct "node3''↦" as "(node3''↦ & node3''₁↦ & node3''₂↦ & _)".
  wp_pures. rewrite shift_0. wp_write. wp_pures.
  rewrite -[Z.to_nat 1]/(1%nat). wp_write. wp_pures.
  rewrite -[Z.to_nat 2]/(2%nat). wp_write. wp_bind (casʳᵃ(_,_,_))%E.

  iCombine "node3''↦ node3''₁↦ node3''₂↦" as "node3''↦".
  iDestruct (view_at_intro_incl with "node3''↦ ⊒V3") as (V3') "(#⊒V3' & %LeV3V3' & node3''↦@V3')".

  (* Inv access 4 *)
  Local Opaque HarrisInternalInv.
  iInv "HInv" as "H" "Hclose".
  Local Transparent HarrisInternalInv.
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (γkn4 γr4 γp4 γni4 γag4 lb4 ub4 γrdom4 lrdom4 kN4 LP4 LPN4 NI4 Mag4) "(Hγg' & Hγr4 &
    Hγkn4 & Hγp4 & Hγni4 & Hγag4 & HkN4 & Hnodes4 & HLP4 & #SInv4 & SND4 & (%VALdom4 & %VALLP4 & %SubLPN4NG4))".
  iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
  destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".

  clear GL3genk3 UBgenk3 Hgenk3 genk3.
  iDestruct (ReachableInv_NodeInfo with "Hγr4 NIγln3") as %γln3NI4.
  iDestruct (big_sepS_delete with "Hnodes4") as "[H Hnodes4]"; [exact γln3NI4|].
  iDestruct "H" as (? γls4 El4 omol4 mol4 ninfo4 Mwr4) "(Ml4● & HMwr4 & %VALdomMwr4 & #NIγln30 &
    [%EQlocninfo30 %CONDkeyninfo3] & Hγw4 & #RESl4@ninfo3 & #Linkl4 & Lastl4)".
  iDestruct (NodeInfo_agree_1 with "NIγln3 NIγln30") as %<-. iClear "NIγln30".
  rewrite EQlocninfo3 in EQlocninfo30. subst node.
  iDestruct (OmoAuth_Linearizable with "Ml4●") as %OMO_GOODl4.
  iDestruct (OmoSnapOmo_get with "Ml4●") as "#Ml4◯".
  iDestruct (OmoAuth_omo_nonempty with "Ml4●") as %Nomol4.
  have NZomol4 : length omol4 ≠ 0 by destruct omol4.
  iPoseProof "RESl4@ninfo3" as "(_ & _ & _ & _ & BInode3)".
  rewrite EQlocninfo3.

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

    iMod (rcu.(Guard_seen_linked) with "G BInode3") as "[G #>H]"; [solve_ndisj|done|].
    iDestruct "H" as (???) "(NI & %EQaid & IDX & ⊒e)".
    iDestruct (NodeInfo_agree_2 with "NIγln3 NI") as %[<- <-]; [done|].
    clear EQaid. iClear "NI".
    iDestruct (SeenEdges_union with "⊒Mγln3 ⊒e") as "⊒Mn3".

    iModIntro. iFrame "G". iExists _. iFrame "⊒Mn3". simpl.
    repeat iExists _. iFrame "IDX". iPureIntro. split; [done|]. set_solver-. }

  iMod (rcu.(Guard_acc) with "GBInode3 G") as "H"; [solve_ndisj|].
  iDestruct "H" as (V3'') "[RES RESreturn]".
  iDestruct (view_join_elim' with "RES ⊒V3'") as (V3''') "(#⊒V3''' & %LeV3'V3''' & RES)".
  iEval (rewrite view_at_later) in "RES".
  iDestruct "RES" as (??) "(>NI & >%EQaid & _ & >omol4↦ & >ro↦ & >dom↦)".
  iEval (rewrite view_at_objective_iff) in "NI".
  iDestruct (NodeInfo_agree_2 with "NIγln3 NI") as %[<- <-]; [by rewrite EQaid EQaidninfo3|].
  clear EQaid. iClear "NI".

  iDestruct "⊒Mn3" as (iMn3) "[⊒iMn3 COND_iMn3]".
  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅
    with "[$Ml4● $omol4↦ $⊒iMn3 $⊒V3''']"); try done; [solve_ndisj|].
  iIntros (b4 el4 genl4 vl4 Vl4 V4 mol4' omol4' eVl4 eVln4)
    "(Pures & _ & #el4✓eVl4 & #eln4✓eVln4 & Ml4● & #⊒V4 & #⊒iMn3'@V4 & omol4↦ & CASE)".
  iDestruct "Pures" as %(Eqgenl4 & eVl4EV & LeV3'''V4).

  iMod ("RESreturn" with "[omol4↦ ro↦ dom↦]") as "G".
  { rewrite view_join_later. iNext.
    iApply (view_join_intro_at with "[omol4↦ ro↦ dom↦] ⊒V4").
    have ? : V3'' ⊔ V3''' ⊑ V4 ⊔ V3'' by solve_lat.
    have ? : (V3'' ⊔ V3''') ⊔ V4 = V4 ⊔ V3'' by solve_lat.
    repeat iExists _. iFrame "NIγln3 HistInv omol4↦ ro↦ dom↦". done. }
  iModIntro.

  iDestruct "CASE" as "[(Pures & _) | [Pures Vw4]]".
  { (* CAS failed. retry *)
    iDestruct "Pures" as %(-> & NEqvl4 & -> & Homol4 & eVln4EV & eVln4SYNC).
    iDestruct (big_sepS_delete_2 with "[Ml4● HMwr4 Hγw4 Lastl4] Hnodes4") as "Hnodes4".
    { repeat iExists _. iFrame "Ml4● NIγln3 HMwr4 RESl4@ninfo3".
      rewrite Homol4 omo_insert_r_write_op.
      iFrame "Hγw4 Lastl4 Linkl4". iPureIntro. done. }

    iMod ("Hclose" with "[Hγr4 Hγkn4 Hγp4 Hγni4 Hγag4 HLP4 HkN4 Hnodes4 SND4]") as "_".
    { repeat iExists _. iFrame "Hγg Hγr4 Hγkn4 Hγp4 Hγni4 Hγag4 HLP4 HkN4 Hnodes4 SInv4 SND4".
      iPureIntro. done. }

    iModIntro. wp_if.
    iDestruct (view_at_elim with "⊒V3' node3''↦@V3'") as "(node3''↦ & node3''₁↦ & node3''₂↦)".
    wp_apply (wp_delete _ _ _ _ [ #node3'; #keyv; #lrdom] with "[node3''↦ node3''₁↦ node3''₂↦ †node3'']");
      [solve_ndisj|simpl;lia|..].
    { rewrite -[Z.to_nat 3]/(3%nat) /=. iSplitR "†node3''"; [|by iLeft].
      do 2 rewrite own_loc_na_vec_cons.
      rewrite own_loc_na_vec_singleton shift_lblock_assoc /=. iFrame. }
    iIntros "_". wp_seq. iApply ("IH" with "AU G"). }

  (* CAS success. Commit `Insert` event *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "Vw4" as (Vw4 (Eqmol4 & Homol4 & eVln4EV & eVln4SYNC & LeVl4V4 &
    NEqVl4V4 & NLeV4Vl4 & NEqV3'''V4 & ->)) "_".
  iEval (rewrite decide_True; [|lia]) in "Linkl4".

  (* Prove that `γln3` is on the latest path from head *)
  iDestruct "Lastl4" as (????) "(#EINFO & [%LAST %EV] & γln3↪γp)".
  rewrite last_lookup' -omo_write_op_length in LAST.
  rewrite Eqgenl4 in LAST. inversion LAST. subst elf. clear LAST.
  iDestruct (OmoEinfo_agree with "el4✓eVl4 EINFO") as %<-. iClear "EINFO".
  rewrite eVl4EV in EV. inversion EV. subst oloc tval. clear EV. simpl.
  iDestruct (ghost_map_lookup with "Hγp4 γln3↪γp") as %γln3LPN4.
  apply lookup_gset_to_gmap_Some in γln3LPN4 as [γln3LP4%VALLP4 _].
  apply elem_of_list_lookup in γln3LP4 as [idxn4 Hidxn4].

  (* Prove that `γln3'` is the immediate successor of `γln3` on the latest path *)
  iAssert (⌜ is_Some (LP4 !! (idxn4 + 1)%nat) ⌝)%I with "[]" as %[γl4 HSidxn4].
  { rewrite lookup_lt_is_Some.
    destruct (le_lt_dec (length LP4) (idxn4 + 1)%nat) as [LE|LT]; [|done].

    iDestruct "SInv4" as (????) "(_ & _ & NIγt & (_ & %LASTLP4 & _ & %EQninfotub))".
    have EQlen : length LP4 = idxn4 + 1 by apply lookup_lt_Some in Hidxn4; lia.
    rewrite last_lookup' EQlen Nat.add_sub in LASTLP4.
    rewrite Hidxn4 in LASTLP4. inversion LASTLP4. subst γt. clear LASTLP4.
    iDestruct (NodeInfo_agree_1 with "NIγln3 NIγt") as %<-. iClear "NIγt". lia. }

  rewrite -{2}(take_drop idxn4 LP4) (drop_S LP4 γln3); [|done].
  iDestruct (big_sepL_app with "HLP4") as "(HLP4l & HLP & HLP4r)".
  iDestruct ("HLP" $! γl4 with "[]") as "H".
  { iPureIntro. rewrite lookup_app_r; [|lia].
    rewrite (_: length (take idxn4 LP4) + 0 + 1 - length (take idxn4 LP4) = 1); [|lia]. simpl.
    rewrite lookup_drop (_: S idxn4 + 0 = idxn4 + 1); [|lia]. done. }

  iDestruct "H" as (? ninfo4 ? esl4 links4') "(%elf & %eVlf & %tval & %Vm & %Hγl3 &
    #NIγln3a & #NIγl4 & [%EQlocninfo4' %LTkeyninfo3ninfo3'] & #elf✓eVlf & %eVlfEV & #elf↪γwm & _ &
    Hγw4' & %LASTesl4 & PBγln3' & %LASTlinks4' & γln3↦rcu & [%EQlenHγl3 %LASTHγl3] & γln3'←rcu & BIG_ILCE)".
  iDestruct (NodeInfo_agree_1 with "NIγln3 NIγln3a") as %<-. iClear "NIγln3a".
  iDestruct (mono_list_auth_own_agree with "Hγw4 Hγw4'") as %[_ <-]. iCombine "Hγw4 Hγw4'" as "Hγw4".
  rewrite last_lookup' -omo_write_op_length Eqgenl4 in LASTesl4. inversion LASTesl4. subst elf. clear LASTesl4.
  iDestruct (OmoEinfo_agree with "el4✓eVl4 elf✓eVlf") as %<-. iClear "elf✓eVlf".
  rewrite eVl4EV in eVlfEV. inversion eVlfEV. subst node' tval Vm. clear eVlfEV.
  rename H0 into EQlocninfo4. rewrite -EQlocninfo4.
  iRename "elf↪γwm" into "el4↪γwm".

  (* Use ABA freedom to show that two nodes have equal aid *)
  destruct (decide (γl4 = γln3')) as [->|NEQγl4γln3']; last first.
  { iAssert (@{ninfo4.(base_view)} rcu.(RcuBlockInfo) γrdom node3' ninfo4.(node_aid) (harris_node_rtype γr γni γag lrdom))%I
      with "[-]" as "#BIγl4".
    { iDestruct (ReachableInv_NodeInfo with "Hγr4 NIγl4") as %γl4NI4.
      destruct (decide (γl4 = γln3)) as [->|NEQγl4γln3].
      { iDestruct (NodeInfo_agree_1 with "NIγln3 NIγl4") as %<-. lia. }
      iDestruct (big_sepS_elem_of _ _ γl4 with "Hnodes4") as "H"; [set_solver +γl4NI4 NEQγl4γln3|].
      iDestruct "H" as (???????) "(_ & _ & _ & NI & [%EQloc _] & _ & RES & _)".
      iDestruct (NodeInfo_agree_1 with "NIγl4 NI") as %<-. iClear "NI".
      rewrite -EQlocninfo4 in EQloc. subst node.
      iDestruct "RES" as "(_ & _ & _ & _ & BI)".
      iEval (rewrite -EQlocninfo4) in "BI". iFrame "BI". }

    iDestruct (big_sepL_lookup with "Linkl4") as "H"; [exact Eqgenl4|].
    iDestruct "H" as (??????) "(_ & _ & _ & _ & el4↪γwm' & NI & _ & γln3@genl4↦rcu & _)".
    iDestruct (ghost_map_elem_agree with "el4↪γwm el4↪γwm'") as %<-. iClear "el4↪γwm'".
    iDestruct (NodeInfo_agree_1 with "NIγl4 NI") as %<-. iClear "NI".
    iEval (rewrite EQaidninfo3) in "γln3@genl4↦rcu".

    iAssert (⌜ rlV !! a3 ⊑ Some (length omol4 - 1) ⌝)%I with "[-]" as %LErlVgenl4.
    { destruct (rlV !! a3) as [n|] eqn:Hn; [|done].
      iAssert (⌜ n ≤ length omol4 - 1 ⌝)%I with "[-]" as %?; [|done].

      iEval (rewrite EQaidninfo3 Hn /=) in "COND_Mn3".
      iDestruct "COND_Mn3" as (??) "[IDX [%EQ %IN]]".
      inversion EQ. subst n0. clear EQ.
      iDestruct (mono_list_auth_idx_lookup with "Hγw4 IDX") as %Hn'.
      apply lookup_lt_Some in Hn'. rewrite -omo_write_op_length in Hn'. iPureIntro. lia. }

    iCombine "IRD G GBInode3 GBInode3' γln3@genl4↦rcu NIγln3' NIγl4" as "RES".
    iDestruct (view_at_intro with "RES") as (V) "[_ RES]".
    iAssert (|={_}=> @{V ⊔ ninfo4.(base_view)} False)%I with "[-]" as ">%"; [|done].

    iDestruct (view_at_mono_2 _ (V ⊔ ninfo4.(base_view)) with "RES") as "RES"; [solve_lat|].
    iDestruct (view_at_mono_2 _ (V ⊔ ninfo4.(base_view)) with "BIγl4") as "BIγl4'"; [solve_lat|].
    iCombine "RES BIγl4'" as "RES". rewrite -view_at_fupd.
    iApply (view_at_mono with "RES"); [done|].
    iIntros "[(#IRD & G & #GBInode3 & #GBInode3' & #γln3@genl4↦rcu & #NIγln3' & #NIγl4) #BIγl4]".

    iMod (rcu.(Guard_protect_RcuPointsTo) with "IRD G GBInode3 γln3@genl4↦rcu BIγl4") as "H"; [solve_ndisj|done|].
    iDestruct "H" as "[G #GBIγl4]".
    iDestruct (rcu.(GuardedBlockInfo_agree) with "GBInode3' GBIγl4") as %EQaid.
    iDestruct (NodeInfo_agree_2 with "NIγln3' NIγl4") as %[<- <-]; [|done].
    rewrite -EQaid EQaidninfo3'. done. }

  iDestruct (NodeInfo_agree_1 with "NIγln3' NIγl4") as %<-. iClear "NIγl4".

  (* Access the per-key invariant for `keyv` *)
  have keyvkN4 : keyv ∈ dom kN4 by apply VALdom4.
  rewrite elem_of_dom in keyvkN4. destruct keyvkN4 as [x kN4keyv].
  iDestruct (big_sepM_delete with "HkN4") as "[H HkN4]"; [exact kN4keyv|].
  iDestruct "H" as (???? Ek4 omok4 ES4 GL4) "(-> & #keyv↪γ' & Mkeyv● & OEI4 & %COND_ES4 &
    GL4● & CESB4 & #OEC4)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".

  (* Obtain the fact that latest abstract state for `keyv` is `None` *)
  rewrite (Zseq_split ninfo3.(node_key) (keyv - 1) (ninfo3'.(node_key) - 1)); [|lia|lia].
  rewrite (_: (keyv - 1 + 1 = keyv)%Z); [|lia].
  iDestruct "BIG_ILCE" as "[BIG_ILCE1 BIG_ILCE2]".
  rewrite (_: Zseq keyv (ninfo3'.(node_key) - 1) = keyv :: Zseq (keyv + 1) (ninfo3'.(node_key) - 1)); last first.
  { rewrite (Zseq_split keyv keyv (ninfo3'.(node_key) - 1)); [|lia|lia].
    rewrite {1}/Zseq (_: Z.to_nat (keyv - keyv + 1) = 1); [|lia].
    rewrite /= (_: (0%nat + keyv)%Z = keyv); [|lia]. done. }
  iDestruct "BIG_ILCE2" as "[H BIG_ILCE2]". iDestruct "H" as (GL4' bstk4 Vstk4)
    "[ILCE (%LASTGL4 & %LeVstk4Vl4 & %LASTGL4st)]".
  iClear "links3◯". clear li3links3 links3.
  iDestruct "ILCE" as (?????? links4) "(#keyv↪γ' & GL4●' & %LASTGL4' & links4● & %LASTlinks4)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".
  iDestruct (mono_list_auth_own_agree with "GL4● GL4●'") as %[_ <-].
  iCombine "GL4● GL4●'" as "GL4●".
  rewrite decide_False in LASTGL4st; [|lia]. subst bstk4.
  rewrite fmap_last LASTGL4' in LASTGL4.
  inversion LASTGL4. subst st. clear LASTGL4.

  (* Obtain another half ownership of per-key OmoAuth from AU *)
  iMod "AU" as (?) "[H [_ Commit]]".
  iDestruct "H" as (???????????????) "(Hγg' & keyv↪γ' & Mkeyv●')".
  iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
  destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & <- & <-). iClear "Hγg'".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".
  iDestruct (OmoAuth_agree with "Mkeyv● Mkeyv●'") as %(_ & <- & <- & <-).
  iCombine "Mkeyv● Mkeyv●'" as "Mkeyv●".
  iDestruct (OmoAuth_Linearizable with "Mkeyv●") as %OMO_GOOD4.
  apply omo_stlist_length in OMO_GOOD4 as EQlenST4. rewrite fmap_length in EQlenST4.

  (* Insert a new `Insert` event *)
  set opId := length Ek4.
  set M' := {[opId]} ∪ M.
  set eVop := mkOmoEvent spec_harris_rcu.Insert V4 M'.

  iDestruct (view_at_mono_2 _ V4 with "⊒M@V3") as "⊒M@V4"; [solve_lat|].
  iMod (OmoAuth_insert_last_no_Token with "Mkeyv● ⊒M@V4 []")
    as "(Mkeyv● & #⊒M'@V4 & #opId✓eVop & _ & WCOMMIT)".
  { have ? : omo.step opId eVop (false, Vstk4) (true, V4).
    { apply per_key_step_Insert; try done; solve_lat. }
    iPureIntro. split_and!; try done. rewrite fmap_last LASTGL4'. done. }
  iDestruct (OmoHbToken_finish with "Mkeyv●") as "[Mkeyv● Mkeyv●']".

  (* Update ghost resources *)
  set Ek4' := Ek4 ++ [eVop].
  set omok4' := omo_append_w omok4 opId [].
  set stlistk4' := GL4.*2 ++ [(true, V4)].
  set li4 := Link γln3 (length El4).

  (* Make append_only_loc for new node *)
  iDestruct "node3''↦@V3'" as "(node3''↦@V3' & node3''₁↦@V3' & node3''₂↦@V3')".
  iAssert (|==> @{V4} (∃ γln3'' γls3'' V4' (eVl0 : omo_event loc_event), ⌜ γln3'' ∉ dom NI4 ⌝ ∗ ⊒V4' ∗
    OmoAuth γln3'' γls3'' (1/2)%Qp [eVl0] (omo_append_w [] 0 []) [(0, (#node3', V4'))] _ ∗ @{V4'} OmoEview γln3'' {[0]} ∗
    append_only_loc node3'' γln3'' ∅ cas_only ∗ OmoEinfo γln3'' 0 eVl0 ∗ ⌜ eVl0.(omo_event.type) = WriteE (#node3', V4') ∧ V4 ⊑ V4' ⌝))%I
      with "[node3''↦@V3']" as ">(%γln3'' & %γls3'' & %V4' & %eVl0 & %NINγln3'' & #⊒V4'@V4 & Ml3''● &
        #⊒Ml3''@V4 & omol3''↦ & #el0✓eVl0 & [%eVl0EV %LeV4V4'])".
  { iAssert (@{V4} ⊒V4)%I with "[]" as "#⊒V4@V4"; [done|].
    iDestruct (view_at_mono_2 _ V4 with "node3''↦@V3'") as "node3''↦@V4"; [solve_lat|].
    iCombine "node3''↦@V4 ⊒V4@V4" as "RES".
    rewrite -view_at_bupd. iApply (view_at_mono with "RES"); [done|]. iIntros "[node3''↦ #⊒V4]".
    iMod (append_only_loc_cas_only_from_na_rel_cofinite (dom NI4) with "⊒V4 node3''↦") as (γln3'' γls3'' V4' eVl0)
      "(%NINγln3'' & #⊒V4' & Ml3''● & [#⊒Ml3''@V4' #⊒V4@V4'] & omol3''↦ & _ & #el0✓eVl0 & [%eVl0EV _])"; [done|].
    iModIntro. repeat iExists _. iSplit; [iPureIntro; exact NINγln3''|]. iFrame "⊒V4' Ml3''● ⊒Ml3''@V4' omol3''↦ el0✓eVl0".
    rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V4@V4'" as %?. done. }
  iAssert (⌜ V4' = V4 ⌝)%I with "[]" as %->.
  { iDestruct (view_at_unfold with "⊒V4'@V4") as "H". rewrite monPred_at_in. iDestruct "H" as %?. solve_lat. }
  iEval (rewrite view_at_objective_iff) in "⊒Ml3''@V4 el0✓eVl0 Ml3''●".

  set li0 := Link γln3'' 0.

  iMod (mono_list_own_alloc [li0]) as (γkg4) "[[Hγkg4 Hγkg4'] #Hγkg4◯]".
  set GL4' := GL4 ++ [(γkg4, (true, V4))].
  iDestruct (mono_list_lb_own_get with "GL4●") as "#GL4'◯".
  iMod (mono_list_auth_own_update GL4' with "GL4●") as "[[GL4● GL4●'] #GL4''◯]"; [by apply prefix_app_r|].
  iMod (mono_list_auth_own_update (omo_write_op omol4') with "Hγw4") as "[[Hγw4 Hγw4'] #Hγw4◯]".
  { rewrite Homol4 omo_append_w_write_op. by apply prefix_app_r. }
  iMod (ghost_map_insert_persist (length El4) γln3'' with "HMwr4") as "[HMwr4 #eln4↪γwm]".
  { rewrite -not_elem_of_dom. unfold not. intros H.
    rewrite VALdomMwr4 elem_of_list_lookup in H. destruct H as [i Hi].
    rewrite -lookup_omo_wr_event in Hi.
    eapply lookup_omo_event_valid in Hi; [|done].
    rewrite lookup_lt_is_Some in Hi. lia. }

  (* Update resources for reachability analysis *)
  iAssert (@{V4} (NodeInit γr γln3 ∗ SeenEdges γln3 {[0]}))%I with "[-]" as "[#Iγln3@V4 #⊒γln3@V4]".
  { iDestruct (view_at_mono_2 _ V4 with "RESl4@ninfo3") as "(H1 & H2 & _)"; [solve_lat|].
    iFrame "H1 H2". }

  iDestruct (OmoLt_get_append_w _ _ _ _ _ _ (length El4) with "[Ml4●] el4✓eVl4") as "#el4<eln4".
  { rewrite -lookup_omo_wr_event in Eqgenl4. eapply lookup_omo_event_valid in Eqgenl4; [|done].
    unfold not. intros. subst el4. rewrite lookup_lt_is_Some in Eqgenl4. lia. }
  { rewrite Homol4. iFrame. }
  iPoseProof "NIγln3" as "(_ & _ & Tγln3)".
  iDestruct (ShadowedBy_overwrite with "Tγln3 el4<eln4") as "#el4←eln4".

  iMod (new_link_to_new_node' γln3'' with "Hγr4 eln4✓eVln4 [$Iγln3@V4]")
    as "(Hγr4 & #Tγln3'' & #Iγln3''@V4 & PBγln3'' & #li4↦ₗγln3'')"; [done|by rewrite eVln4EV|..].
  { iExists _. iFrame "⊒iMn3'@V4". iApply view_at_objective_iff.
    iApply big_sepS_singleton. iExists (length El4). iSplitL; [|iPureIntro; set_solver-].
    iApply (OmoEq_get_from_Einfo with "eln4✓eVln4"). }

  iDestruct (ShadowedBy_insert _ _ _ (Link γln3'' 0) with "el4←eln4 PBγln3''") as "#el4←el0"; [done|].
  iPoseProof "NIγln3'" as "(_ & _ & Tγln3')".
  iMod (new_link_to_existing_node with "PBγln3' [] el4←el0 el0✓eVl0 [] Tγln3'")
    as "[PBγln3' #li0↦ₗγln3']"; [done|by rewrite eVl0EV EQlocninfo3'|].

  iMod (key_op_observed_link _ _ _ _ _ _ li0 with "OEI4 opId✓eVop [$Iγln3''@V4]")
    as "[OEI4 #OE_opId_li0]".
  { unfold not. intros H. apply COND_ES4 in H. rewrite lookup_lt_is_Some in H. lia. }
  { iExists {[0]}. iFrame "⊒Ml3''@V4".
    iApply view_at_objective_iff. iApply big_sepS_singleton.
    iExists 0. iSplitL; [|iPureIntro; set_solver-].
    iApply (OmoEq_get_from_Einfo with "el0✓eVl0"). }

  (* Do an actual commit *)
  iMod ("Commit" $! true with "[$⊒V4 Mkeyv●' WCOMMIT]") as "HΦ".
  { iSplitL "Mkeyv●'"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
    - repeat iExists _. iFrame "Hγg HInv keyv↪γ Iγh NIγh IRD ⊒Mh0 ⊒ninfoh".
      iDestruct (view_at_elim with "⊒V4 ⊒M'@V4") as "$". done.
    - iPureIntro. clear -LeV0V0'' LeV0''V1 LeV1V1'' LeV1''Vl2V2 LeV2V3 LeV3V3' LeV3'V3''' LeV3'''V4. solve_lat. }

  iAssert (|==> @{V4} (∃ γp3'', (node3'' >> 1) ro↦{γp3''} #keyv ∗ (node3'' >> 1) ro⊒{γp3''} #keyv))%I
    with "[node3''₁↦@V3']" as ">(%γp3'' & γln3''ro↦ & #⊒γln3''_ro@V4)".
  { rewrite -view_at_bupd. iApply (view_at_mono with "node3''₁↦@V3'"); [solve_lat|].
    iIntros "pts". iMod (ROPtsTo_from_na with "pts") as (γp3'') "ro↦".
    iDestruct (ROPtsTo_ROSeen with "ro↦") as "#⊒ro".
    iModIntro. iExists _. iFrame "ro↦ ⊒ro". }

  iAssert (|==> @{V4} (∃ γrd3'', (node3'' >> 2) ro↦{γrd3''} #lrdom ∗ (node3'' >> 2) ro⊒{γrd3''} #lrdom))%I
    with "[node3''₂↦@V3']" as ">(%γrd3'' & γln3''dom↦ & #⊒γln3''_dom@V4)".
  { rewrite -view_at_bupd. iApply (view_at_mono with "node3''₂↦@V3'"); [solve_lat|].
    iIntros "pts". iMod (ROPtsTo_from_na with "pts") as (γrd3'') "ro↦".
    iDestruct (ROPtsTo_ROSeen with "ro↦") as "#⊒ro".
    iModIntro. iExists _. iFrame "ro↦ ⊒ro". }

  (* Register the new node into the RCU domain *)
  iMod (mono_list_own_alloc (omo_write_op (omo_append_w [] 0 []))) as (γw3'') "[[Hγw3''a Hγw3''b] #Hγw3''◯]".
  iMod (@ghost_map_alloc_empty _ event_id gname) as (γwm3'') "Hγwm3''".
  iMod (ghost_map_insert_persist 0 γln3' with "Hγwm3''") as "[Hγwm3'' #el0↪γwm]"; [done|].
  iMod (RcuDomain_register_obj _ rcu V4 (harris_node_rtype γr γni γag lrdom) (dom Mag4)
    (λ a,
      let ninfo3'' := mkNodeInfo a γw3'' γwm3'' γls3'' γp3'' γrd3'' keyv node3'' V4 (length GL4) in
      ⎡ghost_map_auth γni 1 (<[γln3'' := ninfo3'']> NI4)⎤ ∗
      ⎡ghost_map_auth γag 1 (<[a := γln3'']> Mag4)⎤ ∗
      NodeInfo γr γni γag γln3'' ninfo3'')%I
    with "[] [†node3''] [omol3''↦ γln3''ro↦ γln3''dom↦ Hγni4 Hγag4]") as "H"; [solve_ndisj|..].
  { iPoseProof "SeenKey@V3" as (??????????????) "(Hγg' & IRD@V3 & _)".
    iEval (rewrite view_at_objective_iff) in "Hγg'".
    iDestruct (HarrisBaseInfo_agree with "Hγg Hγg'") as %EQgname.
    destruct EQgname as (<- & <- & <- & <- & <- & <- & <- & _ & <-). iClear "Hγg'".
    iFrame "IRD@V3". }
  { simpl. rewrite (_: Z.to_nat 3 = 3); [|lia]. iFrame "†node3''". }
  { iIntros (a aNIN).
    set ninfo3'' := mkNodeInfo a γw3'' γwm3'' γls3'' γp3'' γrd3'' keyv node3'' V4 (length GL4).
    iMod (ghost_map_insert_persist γln3'' ninfo3'' with "Hγni4") as "[Hγni4 #γln3''↪γni]".
    { rewrite -not_elem_of_dom. done. }
    iMod (ghost_map_insert_persist a γln3'' with "Hγag4") as "[Hγag4 #a↪γag]".
    { rewrite -not_elem_of_dom. done. }

    iAssert (NodeInfo γr γni γag γln3'' ninfo3'')%I with "[-]" as "#NIγln3''".
    { iFrame "γln3''↪γni a↪γag Tγln3''". }

    iModIntro. iFrame "Hγni4 Hγag4 NIγln3''".
    repeat iExists _. iFrame "NIγln3'' HistInv omol3''↦ γln3''ro↦ γln3''dom↦". iPureIntro. done. }
  iDestruct "H" as (a3'') "(%NINa3'' & #BIγln3''@V4 & γln3''↦rcu & γln3''←rcu & Hγni4 & Hγag4 & #NIγln3'')".
  iEval (rewrite view_at_objective_iff) in "Hγni4 Hγag4 NIγln3''".
  set ninfo3'' := mkNodeInfo a3'' γw3'' γwm3'' γls3'' γp3'' γrd3'' keyv node3'' V4 (length GL4).

  iDestruct (view_at_mono_2 _ V4 with "γln3'←rcu") as "γln3'←rcu"; [solve_lat|].
  iMod (RcuPointsTo_update_obj with "BInode3 γln3↦rcu γln3'←rcu γln3''←rcu []") as "H"; [solve_ndisj|done|..].
  { iDestruct (mono_list_idx_own_get (length Hγl3) with "Hγw4◯") as "IDX".
    { rewrite Homol4 omo_append_w_write_op EQlenHγl3 lookup_app_1_eq. done. }
    repeat iExists _. iFrame "NIγln3 IDX". iSplitR; [iPureIntro; done|].

    iExists _. iFrame "⊒iMn3'@V4". iApply view_at_objective_iff. iApply big_sepS_singleton.
    iExists (length El4). iSplitL; [|iPureIntro; set_solver-].
    iApply (OmoEq_get_from_Einfo with "eln4✓eVln4"). }
  iDestruct "H" as "(γln3↦rcu & γln3'←rcu & γln3''←rcu)". rewrite union_empty_l_L difference_diag_L.
  iDestruct (rcu.(RcuPointsToSnap_get) (length (omo_write_op omol4)) with "γln3↦rcu") as "#γln3@last↦rcu".
  { rewrite -EQlenHγl3 lookup_app_1_eq. done. }

  iMod (RcuPointsTo_link_obj with "γln3''↦rcu γln3'←rcu") as "H".
  iDestruct "H" as "[γln3''↦rcu γln3'←rcu]". rewrite union_empty_l_L /=.
  iDestruct (rcu.(RcuPointsToSnap_get) 0 with "γln3''↦rcu") as "#γln3''@0↦rcu"; [done|].

  (* Close the invariant *)
  iDestruct (OmoSnapOmo_get with "Mkeyv●") as "#Mkeyv◯".
  iDestruct (OmoAuth_OmoEview_obj with "Mkeyv● ⊒M'@V4") as %VALM'.
  iDestruct (OmoAuth_Linearizable with "Mkeyv●") as %OMO_GOODk4'.
  iDestruct (OmoUB_singleton with "opId✓eVop") as "UBopId".
  iDestruct (OmoUB_into_gen _ _ _ _ _ _ _ _ (wr_event (length omok4)) with "Mkeyv● UBopId") as %UBopId.
  { rewrite lookup_omo_wr_event omo_append_w_write_op omo_write_op_length lookup_app_1_eq. done. }

  iMod (mono_list_auth_own_into_pown with "links4●") as "#links4●".
  iAssert ([∗ list] x ∈ GL4, ∃ γgl' st' links',
    ⌜ x = (γgl', st') ⌝ ∗ ⎡mono_list_auth_pown γgl' links'⎤ ∗
    [∗ list] li' ∈ links', ShadowedBy γr li' (Link γln3 (length El4)))%I with "[-]" as "#BIGSB'".
  { iDestruct (big_sepL_lookup with "CESB4") as "H".
    { rewrite last_lookup' in LASTGL4'. exact LASTGL4'. }
    iDestruct "H" as (????) "([%EQ %LElen] & #GL◯ & links● & #SBlinks4 & #BIG)".
    inversion EQ. subst γgl0 st. clear EQ.
    iDestruct (mono_list_auth_own_pown_agree with "links● links4●") as %[_ ->].
    iDestruct (big_sepL_lookup with "BIG") as "#BIG'".
    { rewrite last_lookup in LASTlinks4. exact LASTlinks4. }
    iDestruct (mono_list_auth_lb_valid with "GL4● GL◯") as %[_ PRE].
    iApply big_sepL_forall. iIntros (idx x Hx).

    destruct (decide (idx = length GL4 - 1)) as [->|NEQidx].
    - rewrite last_lookup' in LASTGL4'.
      rewrite LASTGL4' in Hx. inversion Hx. subst x.
      repeat iExists _. iSplit; [done|]. iFrame "links4●".
      iApply big_sepL_forall. iIntros (idx' li' Hidx').
      destruct (decide (idx' = length links4 - 1)) as [->|NEQidx'].
      + rewrite last_lookup' in LASTlinks4.
        rewrite LASTlinks4 in Hidx'. inversion Hidx'. subst li'. clear Hidx'. done.
      + apply lookup_lt_Some in Hidx' as LTidx'.
        iDestruct ("SBlinks4" $! idx' (length links4 - 1)%nat with "[]") as "H".
        { iPureIntro. rewrite last_lookup' in LASTlinks4.
          split_and!; try done. lia. }
        iApply (ShadowedBy_trans with "H"). done.
    - iDestruct (big_sepL_lookup _ _ idx with "BIG'") as (???) "(%EQ & H1 & H2)".
      { apply lookup_lt_Some in Hx as LT. rewrite lookup_take_Some. split; [|lia].
        eapply prefix_lookup_inv; [| |exact PRE].
        - rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in Hx.
        - rewrite lookup_lt_is_Some. lia. }
      inversion EQ. subst x.
      repeat iExists _. iFrame "H1". iSplit; [done|].
      iApply (big_sepL_impl with "H2"). iModIntro. iIntros (???) "H".
      iApply (ShadowedBy_trans with "H"). done. }

  iDestruct (PointedBy_PBSnap_get with "PBγln3''") as "#PBγln3''◯".
  iAssert (PerKeyOmoInv γkn γr kN4)%I with "[HkN4 GL4●' CESB4 OEI4 Hγkg4' Mkeyv●]" as "HkN4".
  { rewrite -{2}(insert_delete kN4 keyv (γkeyv, γskeyv, γkeyvo, γkeyvg)); [|done].
    iApply big_sepM_insert; [by rewrite lookup_delete|]. iFrame "HkN4".

    repeat iExists _. iFrame "GL4●' OEI4 keyv↪γ".
    rewrite fmap_app /=. iFrame "Mkeyv●". iSplitR; [iPureIntro; done|].
    iSplitR; last iSplitL.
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
    - iApply big_sepL_snoc. iFrame "CESB4".
      repeat iExists _. iFrame "GL4'◯ Hγkg4'". iSplit; [done|]. iSplitR.
      + iIntros (i j li lj) "(%Hli & %Hlj & %LTij)".
        destruct i; [|done]. destruct j; [|done]. lia.
      + iApply big_sepL_singleton. rewrite (take_ge GL4 (length GL4)); [|done].
        iApply (big_sepL_impl with "BIGSB'"). iModIntro. iIntros (???) "H".
        iDestruct "H" as (???) "(H1 & H2 & H3)". repeat iExists _. iFrame "H1 H2".
        iApply (big_sepL_impl with "H3"). iModIntro. iIntros (???) "H".
        iApply (ShadowedBy_insert with "H []"); [|iFrame "PBγln3''◯"]. done.
    - iIntros (e eidx Heidx). subst omok4'.
      rewrite lookup_omo_before_append_w in Heidx.
      destruct (decide (eidx = wr_event (length omok4))) as [->|NEQ].
      + rewrite lookup_omo_wr_event omo_append_w_write_op in Heidx.
        rewrite omo_write_op_length lookup_app_1_eq in Heidx.
        inversion Heidx. subst e. clear Heidx.
        iExists γkg4,(true,V4),[li0],li0. iFrame "Hγkg4◯".

        iDestruct (mono_list_idx_own_get (length omok4) with "GL4''◯") as "IDX".
        { rewrite EQlenST4 lookup_app_1_eq. done. }
        iFrame "IDX OE_opId_li0". iPureIntro. rewrite elem_of_list_lookup. exists 0. done.
      + iApply "OEC4". iPureIntro. done. }

  (* FIXME: this style of induction is repeated throughout the proof *)
  iAssert (|==> PerKeyOmoInv γkn γr kN4 ∗ ⎡ghost_map_auth γkn 1 kN4⎤ ∗
    [∗ list] keyv' ∈ Zseq ninfo3.(node_key) (keyv - 1),
      ∃ GL bk Vk, IsLastCE γkn γr γln3 (length El4) keyv' GL ∗
        ⌜ last GL.*2 = Some (bk, Vk) ∧ Vk ⊑ V4
        ∧ if decide (keyv' = ninfo3.(node_key)) then ninfo3.(gen_no) = length GL - 1 ∧ 1 ≤ length GL
        else bk = false ⌝)%I
      with "[HkN4 Hγkn4 BIG_ILCE1]" as ">(HkN4 & Hγkn4 & BIG_ILCE1)".
  { set x := length (Zseq ninfo3.(node_key) (keyv - 1)).
    rewrite (_: Zseq ninfo3.(node_key) (keyv - 1) = take x (Zseq ninfo3.(node_key) (keyv - 1)));
      [|rewrite take_ge; [done|lia]].
    move: x => x. iInduction x as [|x] "IHx".
    - rewrite take_0. iModIntro. iFrame "HkN4 Hγkn4". done.
    - destruct (le_lt_dec (length (Zseq ninfo3.(node_key) (keyv - 1))) x) as [LE|LT].
      { rewrite (take_ge _ (S x)); [|lia]. rewrite (take_ge _ x); [|lia].
        iMod ("IHx" with "HkN4 Hγkn4 BIG_ILCE1") as "H". iModIntro. iFrame "H". }

      have [k Hk] : is_Some (Zseq ninfo3.(node_key) (keyv - 1) !! x) by rewrite lookup_lt_is_Some.
      rewrite (take_S_r _ _ k); [|done].
      iDestruct (big_sepL_snoc with "BIG_ILCE1") as "[BIG_ILCE1 H]".
      iDestruct "H" as (GL bk Vk) "[ILCEk (%LASTGL & %LeVkVl4 & %LASTGLst)]".

      iAssert (⌜ k ∈ dom kN4 ⌝)%I with "[-]" as %kIN.
      { iDestruct "ILCEk" as (???????) "[#k↪γ _]".
        iDestruct (ghost_map_lookup with "Hγkn4 k↪γ") as %kIN.
        iPureIntro. rewrite elem_of_dom kIN. done. }

      iMod (IsLastCE_update with "ILCEk HkN4 el4←eln4") as "[ILCEk HkN4]"; [done|].
      iMod ("IHx" with "HkN4 Hγkn4 BIG_ILCE1") as "(HkN4 & Hγkn4 & BIG_ILCE1)".
      iModIntro. iFrame "HkN4 Hγkn4". iApply big_sepL_snoc. iFrame "BIG_ILCE1".
      iExists GL,bk,Vk. iFrame "ILCEk". iPureIntro.
      split_and!; try done. solve_lat. }

  iAssert (|==> PerKeyOmoInv γkn γr kN4 ∗ ⎡ghost_map_auth γkn 1 kN4⎤ ∗
    [∗ list] keyv' ∈ Zseq keyv (ninfo3'.(node_key) - 1),
      ∃ GL bk Vk, IsLastCE γkn γr γln3'' 0 keyv' GL ∗
        ⌜ last GL.*2 = Some (bk, Vk) ∧ Vk ⊑ V4
        ∧ if decide (keyv' = keyv) then length GL4 = length GL - 1 ∧ 1 ≤ length GL
        else bk = false ⌝)%I
      with "[HkN4 Hγkn4 BIG_ILCE2 GL4● Hγkg4]" as ">(HkN4 & Hγkn4 & BIG_ILCE2)".
      { rewrite (_: Zseq keyv (ninfo3'.(node_key) - 1)
                    = keyv :: Zseq (keyv + 1) (ninfo3'.(node_key) - 1)); [simpl|]; last first.
    { rewrite (Zseq_split keyv keyv (ninfo3'.(node_key) - 1)); try lia.
      rewrite {1}/Zseq (_: Z.to_nat (keyv - keyv + 1) = 1); [|lia]. done. }
    iAssert (∃ GL bk Vk, IsLastCE γkn γr γln3'' 0 keyv GL ∗
      ⌜ last GL.*2 = Some (bk, Vk) ∧ Vk ⊑ V4
      ∧ if decide (keyv = keyv)
      then length GL4 = length GL - 1 ∧ 1 ≤ length GL
      else bk = false ⌝)%I
      with "[GL4● Hγkg4]" as "H"; [|iFrame "H"].
    { iExists GL4',true,V4. iSplit.
      - repeat iExists _. iFrame "keyv↪γ GL4● Hγkg4". simpl. iPureIntro. rewrite last_snoc. done.
      - iPureIntro. split_and!; try done.
        + rewrite fmap_app last_snoc. done.
        + rewrite decide_True; [|done]. rewrite app_length /=. split_and!; try done; lia. }

    set x := length (Zseq (keyv + 1) (ninfo3'.(node_key) - 1)).
    rewrite (_: Zseq (keyv + 1) (ninfo3'.(node_key) - 1) = take x (Zseq (keyv + 1) (ninfo3'.(node_key) - 1)));
      [|rewrite take_ge; [done|lia]].
    move: x => x. iInduction x as [|x] "IHx".
    - rewrite take_0. iModIntro. iFrame "HkN4 Hγkn4". done.
    - destruct (le_lt_dec (length (Zseq (keyv + 1) (ninfo3'.(node_key) - 1))) x) as [LE|LT].
      { rewrite (take_ge _ (S x)); [|lia]. rewrite (take_ge _ x); [|lia].
        iMod ("IHx" with "HkN4 Hγkn4 BIG_ILCE2") as "H". iModIntro. iFrame "H". }

      have [k Hk] : is_Some (Zseq (keyv + 1) (ninfo3'.(node_key) - 1) !! x) by rewrite lookup_lt_is_Some.
      rewrite (take_S_r _ _ k); [|done].
      iDestruct (big_sepL_snoc with "BIG_ILCE2") as "[BIG_ILCE2 H]".
      iDestruct "H" as (GL bk Vk) "[ILCEk (%LASTGL & %LeVkVl4 & %LASTGLst)]".

      iAssert (⌜ k ∈ dom kN4 ⌝)%I with "[-]" as %kIN.
      { iDestruct "ILCEk" as (???????) "[#k↪γ _]".
        iDestruct (ghost_map_lookup with "Hγkn4 k↪γ") as %kIN.
        iPureIntro. rewrite elem_of_dom kIN. done. }

      iMod (IsLastCE_update with "ILCEk HkN4 el4←el0") as "[ILCEk HkN4]"; [done|].
      iMod ("IHx" with "HkN4 Hγkn4 BIG_ILCE2") as "(HkN4 & Hγkn4 & BIG_ILCE2)".
      iModIntro. iFrame "HkN4 Hγkn4". iApply big_sepL_snoc. iFrame "BIG_ILCE2".
      iExists GL,bk,Vk. iFrame "ILCEk". iPureIntro. split_and!; try done; [solve_lat|].
      apply lookup_Zseq_Some in Hk as [? _]. rewrite decide_False; [|lia].
      rewrite decide_False in LASTGLst; [|lia]. done. }

  iAssert (∃ bk Vk, IsCE γkn γln3 (length El4) ninfo3.(node_key) ninfo3.(gen_no) (bk, Vk) ∗
    ⌜ Vk ⊑ V4 ⌝)%I with "[-]" as "#ICEkeyvl4".
  { iDestruct (big_sepL_lookup _ _ 0 with "BIG_ILCE1") as (???) "[ILCE %HGL]".
    { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia]. done. }
    rewrite (_: ((0 + 0)%nat + ninfo3.(node_key) = ninfo3.(node_key))%Z); [|lia].
    rewrite decide_True in HGL; [|lia]. destruct HGL as (LASTGL & LeVkV4 & -> & HGL).
    iDestruct (IsLastCE_IsCE with "ILCE") as "ICE"; [done|].

    repeat iExists _. iFrame "ICE". iPureIntro. done. }

  iAssert ([∗ list] keyv' ∈ Zseq (ninfo3.(node_key) + 1) (keyv - 1),
    ∃ gen Vk, IsCE γkn γln3 (length El4) keyv' gen (false, Vk) ∗ ⌜ Vk ⊑ V4 ⌝)%I
    with "[-]" as "#ICE1".
  { rewrite (Zseq_split ninfo3.(node_key) ninfo3.(node_key) (keyv - 1)); [|lia|lia].
    iDestruct (big_sepL_app with "BIG_ILCE1") as "[_ BIG_ILCE1]".
    iApply (big_sepL_impl with "BIG_ILCE1"). iModIntro. iIntros (idx k Hidx) "H".
    iDestruct "H" as (GL bk Vk) "[ILCE (%LASTGL & %LeVkV4 & %LASTGLst)]".
    apply lookup_Zseq_Some in Hidx as [LEidx _].
    rewrite decide_False in LASTGLst; [|lia]. subst bk.
    iDestruct (IsLastCE_IsCE with "ILCE") as "ICE"; [done|].
    repeat iExists _. iFrame "ICE". iPureIntro. done. }

  iAssert (IsCE γkn γln3'' 0 keyv (length GL4) (true, V4))%I with "[-]" as "#ICEkeyv".
  { repeat iExists _. iFrame "keyv↪γ".
    iDestruct (mono_list_idx_own_get (length GL4) with "GL4''◯") as "IDX"; [by rewrite lookup_app_1_eq|].
    iFrame "IDX Hγkg4◯". iPureIntro. set_solver-. }

  (* FIXME: repetition with previous *)
  iAssert ([∗ list] keyv' ∈ Zseq (keyv + 1) (ninfo3'.(node_key) - 1),
    ∃ gen Vk, IsCE γkn γln3'' 0 keyv' gen (false, Vk) ∗ ⌜ Vk ⊑ V4⌝)%I
    with "[-]" as "#ICE2".
  { rewrite (Zseq_split keyv keyv (ninfo3'.(node_key) - 1)); [|lia|lia].
    iDestruct (big_sepL_app with "BIG_ILCE2") as "[_ BIG_ILCE2]".
    iApply (big_sepL_impl with "BIG_ILCE2"). iModIntro. iIntros (idx k Hidx) "H".
    iDestruct "H" as (GL bk Vk) "[ILCE (%LASTGL & %LeVkV4 & %LASTGLst)]".
    apply lookup_Zseq_Some in Hidx as [LEidx _].
    rewrite decide_False in LASTGLst; [|lia]. subst bk.
    iDestruct (IsLastCE_IsCE with "ILCE") as "ICE"; [done|].
    repeat iExists _. iFrame "ICE". iPureIntro. done. }

  iMod (ghost_map_insert γln3'' 0 with "Hγp4") as "[Hγp4 γln3''↪γp]".
  { rewrite lookup_gset_to_gmap_None. set_solver +NINγln3'' SubLPN4NG4. }
  rewrite -gset_to_gmap_union_singleton.

  iAssert (NodesInv rcuN rcu γr γkn γp γni γag γrdom lrdom ({[γln3'']} ∪ (dom NI4)) lb ub)%I with "[Hnodes4 γln3↪γp
    Ml4● Ml3''● Hγw4' Hγw3''b γln3''↪γp HMwr4 Hγwm3'']" as "Hnodes4".
  { iDestruct (big_sepS_delete_2 with "[Ml4● Hγw4' γln3↪γp HMwr4] Hnodes4") as "Hnodes4".
    { repeat iExists _. iFrame "Ml4● NIγln3 RESl4@ninfo3 Hγw4' HMwr4".
      rewrite (@decide_True _ (ninfo3.(node_key) ≠ ub)); [|lia]. iSplitR; last iSplitR; last iSplitR.
      - iPureIntro. intros e. rewrite dom_insert_L elem_of_union elem_of_singleton.
        rewrite Homol4 omo_append_w_write_op elem_of_app elem_of_list_singleton. split.
        + intros eIN. destruct eIN as [-> | eIN]; [by right|]. left.
          by rewrite VALdomMwr4 in eIN.
        + intros eIN. destruct eIN as [eIN | ->]; [|by left]. right.
          by rewrite -VALdomMwr4 in eIN.
      - iPureIntro. split_and!; try done.
      - rewrite Homol4 omo_append_w_write_op. iApply big_sepL_snoc. iFrame "Linkl4".
        repeat iExists _. iFrame "eln4✓eVln4 eln4↪γwm li4↦ₗγln3'' NIγln3'' γln3@last↦rcu".
        iSplit. { iApply (OmoEview_mono_obj with "⊒iMn3'@V4"); set_solver-. }
        iSplit. { iPureIntro; rewrite eVln4EV; split; [done|]; by left. }

        iFrame "ICE1". iSplitR.
        { rewrite -omo_write_op_length {2}(_: length omol4 = S (length omol4 - 1)); [|lia].
          iDestruct (mono_list_idx_own_get (length omol4 - 1)%nat with "Hγw4◯") as "IDX".
          { rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in Eqgenl4. }
          repeat iExists _. iFrame "IDX el4✓eVl4". iPureIntro. rewrite eVl4EV. done. }

        iSplit; [done|]. iSplit; [done|].
        destruct (decide (ninfo3.(node_key) = lb)) as [->|NEQninfo3lb]; [done|]. simpl.

        iDestruct "ICEkeyvl4" as (bk Vk) "[ICEkeyvl4 %Le]".
        iAssert (⌜ bk = true ⌝)%I with "[-]" as %->.
        { iDestruct (big_sepL_lookup with "Linkl4") as "H"; [exact Eqgenl4|].
          iDestruct "H" as (??????) "(EINFO & _ & [%EV _] & _ & _ & _ & _ & _ & _ & _ & CASE & _)".
          iDestruct (OmoEinfo_agree with "el4✓eVl4 EINFO") as %<-. iClear "EINFO".
          rewrite eVl4EV in EV. inversion EV. subst node' tval Vm. clear EV.
          iEval (rewrite decide_False; [|lia]) in "CASE".
          iDestruct "CASE" as (?) "[ICE _]".
          iDestruct (IsCE_agree with "ICEkeyvl4 ICE") as %EQ.
          inversion EQ. done. }

        repeat iExists _. iFrame "ICEkeyvl4". iPureIntro. done.
      - repeat iExists _. rewrite Homol4 omo_append_w_write_op last_snoc. iFrame "eln4✓eVln4".
        iSplitR; [rewrite eVln4EV; done|]. simpl. done. }

    iApply big_sepS_insert; [done|]. iFrame "Hnodes4".
    repeat iExists _. iFrame "Ml3''● NIγln3'' Hγwm3'' Hγw3''b".
    iSplitR; last iSplitR; last iSplitR; last iSplitR.
    - iPureIntro. rewrite dom_insert_L dom_empty_L (_: {[0]} ∪ ∅ = {[0]}); [|set_solver-].
      intros e. rewrite /= elem_of_singleton elem_of_list_singleton. done.
    - iPureIntro. split; [done|]. subst ninfo3''. simpl. lia.
    - iFrame "Iγln3''@V4 ⊒γln3''_ro@V4 ⊒γln3''_dom@V4 BIγln3''@V4".
      iExists _. iFrame "⊒Ml3''@V4". iApply view_at_objective_iff. iApply big_sepS_singleton.
      iExists 0. iSplitL; [|iPureIntro; set_solver-].
      iApply (OmoEq_get_from_Einfo with "el0✓eVl0").
    - rewrite (@decide_True _ (ninfo3''.(node_key) ≠ ub)); [|subst ninfo3''; simpl; lia].
      iApply big_sepL_singleton. repeat iExists _. simpl.
      iFrame "el0✓eVl0 li0↦ₗγln3' el0↪γwm NIγln3' ⊒Ml3''@V4 ICE2 γln3''@0↦rcu".
      iSplitR. { iPureIntro. rewrite eVl0EV. split; [done|]. by left. }
      iSplitR; [done|]. iSplitR; [done|]. iSplitR. { iPureIntro. split; [|done]. solve_lat. }
      rewrite (@decide_False _ (keyv = lb)); [|lia]. repeat iExists _. iFrame "ICEkeyv". iPureIntro. done.
    - repeat iExists _. iFrame "el0✓eVl0". rewrite eVl0EV. iSplitR; [done|]. simpl. done. }

  iAssert (LatestPath rcuN rcu γkn γr γp γni γag γrdom (take (S idxn4) LP4 ++ γln3'' :: drop (S idxn4) LP4))%I
    with "[HLP4l HLP4r PBγln3'' PBγln3' BIG_ILCE1 BIG_ILCE2 Hγw4 Hγw3''a γln3↦rcu γln3''←rcu γln3''↦rcu γln3'←rcu]" as "HLP4".
  { iApply big_sepL_app. simpl. iSplitR "HLP4r PBγln3' BIG_ILCE2 Hγw3''a γln3''↦rcu γln3'←rcu".
    - erewrite take_S_r; [|done]. iApply big_sepL_snoc. iSplitL "HLP4l".
      + iApply (big_sepL_impl with "HLP4l"). iModIntro. iIntros (idx n Hn) "H".
        iIntros (γl' Hγl'). iApply ("H" $! γl' with "[]"). iPureIntro.

        apply lookup_lt_Some in Hidxn4 as LTidxn4. apply lookup_lt_Some in Hn as LTidx.
        rewrite lookup_app_l in Hγl'; [|rewrite app_length /=; lia].
        destruct (decide (idx + 1 = length (take idxn4 LP4))) as [EQidx|NEQidx].
        * rewrite lookup_app_r; [|lia]. rewrite -EQidx (_: idx + 1 - (idx + 1) = 0); [|lia]. simpl.
          rewrite EQidx lookup_app_1_eq in Hγl'. done.
        * rewrite lookup_app_l; [|lia].
          rewrite lookup_app_1_ne in Hγl'; [|done]. done.
      + iIntros (γl' Hγl'). rewrite lookup_app_r in Hγl'; [|by rewrite app_length /=; lia].
        rewrite app_length /= (_: length (take idxn4 LP4) + 1 - (length (take idxn4 LP4) + 1) = 0) in Hγl'; [|lia].
        inversion Hγl'. subst γl'. clear Hγl'.

        repeat iExists _. iFrame "NIγln3 NIγln3'' eln4✓eVln4 PBγln3'' eln4↪γwm γln3↦rcu".
        rewrite app_length /= Nat.add_sub. iFrame "γln3''←rcu".
        iSplitR; [done|]. rewrite eVln4EV. iSplitR; [done|]. iSplitR; [done|].
        iFrame "Hγw4 BIG_ILCE1". iPureIntro.
        rewrite Homol4 omo_append_w_write_op !last_snoc !app_length /=. split_and!; try done. lia.
    - iSplitR "HLP4r".
      + iIntros (γl' Hγl'). rewrite lookup_app_r in Hγl'; [|lia].
        rewrite (_: length (take (S idxn4) LP4) + 0 + 1 - length (take (S idxn4) LP4) = 1) in Hγl'; [|lia].
        rewrite /= lookup_drop (_: S idxn4 + 0 = idxn4 + 1) in Hγl'; [|lia].
        rewrite HSidxn4 in Hγl'. inversion Hγl'. subst γl'. clear Hγl'.

        repeat iExists _. iFrame "NIγln3'' NIγln3' el0✓eVl0 Hγw3''a PBγln3' el0↪γwm γln3''↦rcu γln3'←rcu".
        iSplitR; [done|]. rewrite eVl0EV. iSplitR; [done|]. iSplitR; [done|]. iFrame "BIG_ILCE2".
        iPureIntro. rewrite last_snoc /=. split_and!; try done.
      + iApply (big_sepL_impl with "HLP4r"). iModIntro. iIntros (idx γl Hγl) "H".
        iIntros (γl' Hγl'). iApply ("H" $! γl'). iPureIntro.
        rewrite lookup_app_r in Hγl'; [|lia]. rewrite lookup_app_r; [|lia].
        rewrite (_: length (take (S idxn4) LP4) + S idx + 1 - length (take (S idxn4) LP4) = S (S idx)) in Hγl'; [|lia].
        rewrite (_: length (take idxn4 LP4) + S idx + 1 - length (take idxn4 LP4) = S (S idx)); [|lia]. done. }

  iMod ("Hclose" with "[Hγr4 Hγkn4 Hγp4 Hγni4 Hγag4 HLP4 HkN4 Hnodes4 SND4]") as "_".
  { repeat iExists _. iFrame "Hγg Hγkn4 Hγp4 Hγni4 Hγag4 HLP4 HkN4 SND4".
    rewrite dom_insert_L. iFrame "Hγr4 Hnodes4". iSplitL.
    - iDestruct "SInv4" as (????) "(Iγh' & NIγh' & NIγt & (%H1 & %H2 & %H3 & %H4))".
      iDestruct (InitNode_agree with "Iγh Iγh'") as %<-. iClear "Iγh'".
      iDestruct (NodeInfo_agree_1 with "NIγh NIγh'") as %<-. iClear "NIγh'".
      apply lookup_lt_Some in HSidxn4 as LTSidxn4.
      repeat iExists _. iFrame "Iγh NIγt NIγh". iPureIntro. split_and!; try done.
      + rewrite lookup_app_l; [|by rewrite take_length; lia].
        rewrite lookup_take_Some. split; [|lia]. done.
      + rewrite last_lookup' app_length /= take_length drop_length.
        rewrite Nat.min_l; [|lia].
        rewrite (_: S idxn4 + S (length LP4 - S idxn4) - 1 = length LP4); [|lia].
        rewrite lookup_app_r; [|by rewrite take_length; lia].
        rewrite take_length Nat.min_l; [|lia].
        rewrite (_: length LP4 - S idxn4 = S (length LP4 - S idxn4 - 1)); [|lia]. simpl.
        rewrite lookup_drop (_: S idxn4 + (length LP4 - S idxn4 - 1) = length LP4 - 1); [|lia].
        rewrite last_lookup' in H2. done.
    - iPureIntro. split_and!; try done.
      + rewrite /LP_valid. intros γn IN. rewrite elem_of_union elem_of_singleton in IN.
        destruct IN as [-> | IN]; [set_solver-|].
        apply VALLP4 in IN. rewrite -(take_drop (S idxn4) LP4) in IN. set_solver +IN.
      + set_solver +SubLPN4NG4. }

  (* Deactivate the guard and finish the insert operation *)
  iModIntro. wp_if. wp_let.
  wp_apply (rcu.(guard_deactivate_spec) with "IRD [$G]").
  iIntros "G". wp_pures. iApply ("HΦ" with "G").
Qed.

End Harris_insert.
