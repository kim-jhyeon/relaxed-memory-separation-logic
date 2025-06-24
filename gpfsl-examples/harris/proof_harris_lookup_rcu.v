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

Section Harris_lookup.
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

Lemma harris_lookup_spec (hfind : val) :
  harris_find_spec_weak' N rcuN rcu hfind →
  @harris_lookup_spec' _ N _ _ (code_harris_operations_rcu.harris_lookup rcu hfind) Key (SeenKey rcuN rcu N) rcu.
Proof.
  intros hfind_spec. rewrite /harris_lookup_spec'. intros.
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

  iModIntro. wp_pure _ credit:"£". wp_apply wp_new; [done|lia|done|].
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

  (* Deactivate the guard, delete our cursor *)
  wp_apply wp_fupd. wp_pure _ credit:"£".
  wp_apply (rcu.(guard_deactivate_spec) with "IRD [$G]"). iIntros "G". wp_seq.
  wp_apply (wp_delete _ _ _ _ [ #node3; #node3'] with "[c0↦ c1↦ †c]"); [solve_ndisj|simpl;lia|..].
  { rewrite -[Z.to_nat 2]/(2%nat) /=. iSplitR "†c"; [|by iLeft].
    rewrite own_loc_na_vec_cons own_loc_na_vec_singleton. iFrame. }
  iIntros "_". wp_pures.

  destruct b3.
  - (* Found `keyv`. Commit `Lookup true` *)
    iDestruct "Hb3" as (ninfo3') "(#NIninfo3' & #⊒Mli3 & (%EQlocninfo3' & %EQaidninfo3' & %EQkeyninfo3' &
      %EQgenninfo3' & %Leninfo3'V3) & #NIninfo3)".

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

    iMod ("Commit" $! true with "[$⊒V3 Mkeyv●' RCOMMIT]") as "HΦ".
    { iSplitL "Mkeyv●'"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
      - repeat iExists _. iFrame "Hγg keyv↪γ Iγh HInv NIγh IRD ⊒Mh0 ⊒ninfoh".
        iDestruct (view_at_elim with "⊒V3 ⊒M'@V3") as "$". done.
      - iPureIntro. clear -LeV0V0'' LeV0''V1 LeV1V1'' LeV1''Vl2V2 LeV2V3. solve_lat. }

    iMod ("Hclose" with "[Hγr4 Hγkn4 Hγp4 Hγni4 Hγag4 HLP4 HkN4 Hnodes4 SND4]") as "_".
    { repeat iExists _. iFrame "Hγg Hγr4 Hγkn4 Hγp4 Hγni4 Hγag4 HLP4 HkN4 Hnodes4 SInv4 SND4".
      iPureIntro. done. }

    iModIntro. iApply ("HΦ" with "G").
  - (* Cannot find `keyv`. Commit `Lookup false` *)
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
    { iSplitL "Mkeyv●'"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
      - repeat iExists _. iFrame "Hγg keyv↪γ Iγh HInv NIγh IRD ⊒Mh0 ⊒ninfoh".
        iDestruct (view_at_elim with "⊒V3 ⊒M'@V3") as "$". done.
      - iPureIntro. clear -LeV0V0'' LeV0''V1 LeV1V1'' LeV1''Vl2V2 LeV2V3. solve_lat. }

    iMod ("Hclose" with "[Hγr4 Hγkn4 Hγp4 Hγni4 Hγag4 HLP4 HkN4 Hnodes4 SND4]") as "_".
    { repeat iExists _. iFrame "Hγg Hγr4 Hγkn4 Hγp4 Hγni4 Hγag4 HLP4 HkN4 Hnodes4 SInv4 SND4".
      iPureIntro. done. }

    iModIntro. iApply ("HΦ" with "G").
Qed.

End Harris_lookup.
