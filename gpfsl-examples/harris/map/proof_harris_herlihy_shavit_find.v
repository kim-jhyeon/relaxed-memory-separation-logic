From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.harris.map Require Import code_harris_operations spec_harris proof_harris_def_lemma.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc reachability.

Local Instance frame_exist_instantiate_disabled :
  FrameInstantiateExistDisabled := {}.

Section Harris_herlihy_shavit_find.
Context `{!noprolG Σ, !atomicG Σ, !harrisG Σ}.

Local Notation iProp := (iProp Σ).
Local Notation vProp := (vProp Σ).

Implicit Types
  (γg γk γs γks γkn γr γl γls γkg γgl γp γw γa γgn γko : gname) (lb ub keyv : Z) (l node : loc)
  (nodes : gset gname)
  (kM : gmap Z (gname * eView))
  (kN : gmap Z (gname * gname * gname * gname)) (LP : list loc) (LPN : gset loc)
  (E : history harris_event) (El : history loc_event) (eVl : omo_event loc_event)
  (GL : list (gname * per_key_state))
  (OL : list ((Z * (gname * gname * (history harris_event) * omoT * list per_key_state)) * (gname * gname)))
  (NG : gmap loc gname).

Local Open Scope nat_scope.

Definition HHSLoopInv γr γgn γk γko γh p M eh l lc lb keyv : vProp :=
  ∃ np nf np',
    HLoopInvInternal p (length p - 1) γr γgn γk γko γh M eh l lb keyv np nf np' ∗
    lc ↦ #np ∗ (lc >> 1) ↦ #nf.

Lemma harris_herlihy_shavit_find_spec :
  harris_find_spec_weak' harris_herlihy_shavit_find.
Proof.
  iIntros (N DISJ l lc tid γg γkn γr γp). iIntros (γgn γk γks γko γkg γh M V0 keyv lb ub).
  iIntros (eh eVh nl LTlb LTub eVhEV) "#⊒V0 #SeenKey #Hγg #keyv↪γ #Tl #eh✓eVh".

  iDestruct "SeenKey" as (??????????) "(%& %Vkl & Hγg' &
    keyv↪γ' & ⊒M & HInv & Tγh & Iγh & HMl₁ & ⊒Mh0 & ⊒Vkl & %CONDkeyv)".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn0 γr0 γp0 γgn0 lb0 ub0. clear EQgname. iClear "Hγg'".
  iDestruct (NodeTracked'_agree_2 with "Tl Tγh") as %<-.
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".

  iIntros (Φ) "!> (lc↦ & lc₁↦ & LInv) HΦ".

  set p := [Link γh eh].
  iAssert (HHSLoopInv γr γgn γk γko γh p M eh l lc lb keyv)%I with "[LInv lc↦ lc₁↦]" as "LInv".
  { repeat iExists _. iFrame "LInv lc↦ lc₁↦". }
  iCombine "LInv ⊒Mh0 ⊒Vkl ⊒M" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0") as (V1)
    "(#⊒V1 & %LeV0V1 & (LInv@V1 & #⊒Mh0@V1 & #⊒Vkl@V1 & #⊒M@V1))".
  iDestruct (view_at_unfold with "⊒Vkl@V1") as "⊒Vkl@V1'".
  rewrite monPred_at_in. iDestruct "⊒Vkl@V1'" as %LeVklV1. iClear "⊒Vkl@V1".
  move: p => p. iLöb as "IH" forall (p V1 LeV0V1 LeVklV1) "⊒V1 ⊒Mh0@V1 ⊒M@V1".

  iDestruct "LInv@V1" as (???) "(H & lc↦ & lc₁↦)".
  iDestruct "H" as (????????) "(PATH✓ & %Hp & #lip✓eVlp & #lif✓eVlf & #Tnp & (%γnf & #Tnf & #lif↦ₗγnf) &
    (%Lnpidx & %Ltzpkeyv & %Hpidx & %eVlpEV & %LASTp & %eVlfEV) & [%Ln0 %EQLn] & #Ln✓ & %INCLLn & #HMLn & #LDLn)".
  apply lookup_lt_Some in Hpidx as LTpidx. rewrite !view_at_objective_iff.
  rewrite -last_lookup' LASTp in Hpidx. inversion Hpidx. subst lip. clear Hpidx.
  iDestruct (OmoEinfo_agree with "lif✓eVlf lip✓eVlp") as %<-. iClear "lip✓eVlp".
  rewrite eVlfEV in eVlpEV. inversion eVlpEV. subst np' tvalp. clear eVlpEV.
  iDestruct (view_at_elim with "⊒V1 lc₁↦") as "lc₁↦".

  wp_lam. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (! _)%E.

  (* Inv access 1 *)
  iInv "HInv" as ">H" "Hclose".
  iDestruct "H" as (γkn1 γr1 γp1 γgn1 lb1 ub1 kN1 nodes1 LP1 LPN1) "(%NG1 & Hγg' & Hγr1 &
    Hγkn1 & Hγp1 & Hγgn1 & HkN1 & Hnodes1 & HLP1 & HLnode1 & #TNG1 & (%VALdom1 & %VALLP1 &
    %SubLPN1NG1 & %LPl1 & %LTlb1ub1))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn1 γr1 γp1 γgn1 lb1 ub1. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr1 Tnf") as %INnfnodes1.
  iDestruct (big_sepS_delete with "Hnodes1") as "[H Hnodes1]"; [exact INnfnodes1|].
  iDestruct "H" as (γl1 γls1 El1 omol1 mol1 keyv1 dval1 Vb1 Vk1 genk1 γw1)
    "(Ml1● & omol1↦ & #HMl1 & #HMl1₁ & %COND_dval1 & Hγw1 & #Tγl1 & RESl1 & Linkl1 & LastLinkl1)".
  iDestruct (NodeTracked'_agree_1 with "Tnf Tγl1") as %<-. iClear "Tγl1".

  iAssert (SeenEdges γnf {[0]} ∗ ⌜ Vk1 ⊑ V1 ∧ (∃ zf, last Ln.*2 = Some zf ∧ (zf < keyv1)%Z) ⌝)%I
    with "[-]" as "[#⊒Mnf0 [%LeVk1V1 %LTLASTLnkeyv1]]".
  { rewrite last_lookup' in LASTp.
    have [[n nz] Hlz] : is_Some (Ln !! (length p - 1)).
    { rewrite EQLn -last_lookup' last_is_Some. unfold not. intros. subst Ln. by destruct p. }
    iDestruct "PATH✓" as "(_ & _ & BIG)". iClear "LDLn".
    rewrite big_sepL2_lookup; [|done|done].
    iDestruct "BIG" as (?) "(#Wmsg & #lif✓eVlf' & _ & #⊒eVl@V1)". rewrite !view_at_objective_iff.
    iDestruct (OmoEinfo_agree with "lif✓eVlf lif✓eVlf'") as %<-. iClear "lif✓eVlf'".
    iDestruct "Wmsg" as (???) "(Tn & HMn & Hγw◯ & %lifINesl)". simpl.
    rewrite elem_of_list_lookup in lifINesl. destruct lifINesl as [idx Hidx].
    iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDX"; [exact Hidx|].

    (* Prove that lif.(node) ≠ γnf. Then we access `NodesInfo` with `lif.(node)` *)
    destruct (decide (lif.(node) = γnf)) as [<-|NEQlif].
    { iDestruct (NodeTracked'_agree_1 with "Tnf Tn") as %->.
      iDestruct (meta_agree with "HMl1 HMn") as %[<- <-]%pair_inj. iClear "HMn".
      iDestruct (mono_list_auth_idx_lookup with "Hγw1 IDX") as %Hlif.

      destruct (decide (keyv1 ≠ ub)); last first.
      { iDestruct "Linkl1" as (?) "[#EINFO [%Hwr %EV]]".
        rewrite Hwr in Hlif. destruct idx; [|done]. inversion Hlif.
        iDestruct (OmoEinfo_agree with "lif✓eVlf EINFO") as %<-.
        rewrite EV in eVlfEV. inversion eVlfEV. }
      iDestruct (big_sepL_lookup with "Linkl1") as "H"; [exact Hlif|].
      iDestruct "H" as (????????) "(#EINFO & _ & [%EV _] & _ & #HMl1₁' & _ & _ & [_ %LT] & _)".
      iDestruct (OmoEinfo_agree with "lif✓eVlf EINFO") as %<-.
      rewrite EV in eVlfEV. inversion eVlfEV. subst node' tval.
      iDestruct (meta_agree with "HMl1₁ HMl1₁'") as %[[<- <-]%pair_inj <-]%pair_inj. lia. }

    iDestruct (ReachableInv_NodeTracked' with "Hγr1 Tn") as %INn.
    iDestruct (big_sepS_delete _ _ lif.(node) with "Hnodes1") as "[H Hnodes1]"; [set_solver +INn NEQlif|].
    iDestruct "H" as (???????????) "(Ml● & _ & #HMn' & #HMn₁ & _ & Hγw & #Tn' & _ & Link & _)".
    iDestruct (NodeTracked'_agree_1 with "Tn Tn'") as %<-. iClear "Tn'".
    iDestruct (meta_agree with "HMn HMn'") as %[<- <-]%pair_inj. iClear "HMn'".
    iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hlif.

    destruct (decide (keyv0 ≠ ub)); last first.
    { iDestruct "Link" as (?) "[#EINFO [%Hwr %EV]]".
      rewrite Hwr in Hlif. destruct idx; [|done]. inversion Hlif.
      iDestruct (OmoEinfo_agree with "lif✓eVlf EINFO") as %<-.
      rewrite EV in eVlfEV. inversion eVlfEV. }
    iDestruct (big_sepL_lookup with "Link") as "H"; [exact Hlif|].
    iDestruct "H" as (????????) "(#EINFO & _ & [%EV _] & _ & #HMnf₁ & #Tnf' & _ & [%LeVk1Vm %LTkey] & _)".
    iDestruct (OmoEinfo_agree with "lif✓eVlf EINFO") as %<-.
    rewrite EV in eVlfEV. inversion eVlfEV. subst node' tval.
    iDestruct (meta_agree with "HMl1₁ HMnf₁") as %[[<- <-]%pair_inj <-]%pair_inj.
    iDestruct (NodeTracked'_agree_2 with "Tnf Tnf'") as %<-.
    iDestruct (big_sepL_lookup with "HMLn") as (??) "HMn₁'"; [exact Hlz|]. simpl.
    iDestruct (meta_agree with "HMn₁ HMn₁'") as %[[-> <-]%pair_inj <-]%pair_inj. iClear "HMn₁'".

    iDestruct (view_at_unfold with "⊒eVl@V1") as "⊒eVl@V1'".
    rewrite monPred_at_in. iDestruct "⊒eVl@V1'" as %LeVmV1. rewrite EV /= in LeVmV1.
    iDestruct (view_at_mono_2 _ V1 with "RESl1") as "RESl1"; [solve_lat|].
    iDestruct (view_at_elim with "⊒V1 RESl1") as "(_ & #Seen & _)".
    iFrame "Seen". iPureIntro. split; [solve_lat|].
    exists nz. split; [|done]. rewrite fmap_last last_lookup' -EQLn Hlz. done. }

  iDestruct (NodeResource_dup with "RESl1") as "[RESl1 RESl1']".
  iDestruct (view_at_mono_2 _ V1 with "RESl1") as "RESl1"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V1 RESl1") as "(_ & _ & [% nf₁↦] & _)". wp_read.

  (* Close the invariant *)
  iDestruct (big_sepS_delete_2 with "[Ml1● omol1↦ Hγw1 Linkl1 LastLinkl1 RESl1'] Hnodes1") as "Hnodes1".
  { repeat iExists _. iFrame "Ml1● omol1↦ Hγw1 Linkl1 LastLinkl1 HMl1 HMl1₁ Tnf RESl1'". done. }
  iMod ("Hclose" with "[Hγr1 Hγkn1 Hγp1 HkN1 HLP1 HLnode1 Hnodes1 Hγgn1]") as "_".
  { repeat iExists _. iFrame "∗#". done. }

  have [LTkeyv1keyv|LEkeyvkeyv1] : (keyv1 < keyv ∨ keyv ≤ keyv1)%Z by lia.
  { (* Current node has smaller key value. Proceed to next iteration *)
    iModIntro. wp_pures.
    rewrite bool_decide_true; [|lia].
    iDestruct (view_at_elim with "⊒V1 lc↦") as "lc↦".
    wp_pures. rewrite !shift_0. wp_write.
    wp_pures. rewrite shift_0 -[Z.to_nat 1]/(1%nat). wp_bind (!ᵃᶜ_)%E.

    (* Inv access 2 *)
    iInv "HInv" as ">H" "Hclose".
    iDestruct "H" as (γkn2 γr2 γp2 γgn2 lb2 ub2 kN2 nodes2 LP2 LPN2) "(%NG2 & Hγg' & Hγr2 &
      Hγkn2 & Hγp2 & Hγgn2 & HkN2 & Hnodes2 & HLP2 & HLnode2 & #TNG2 & (%VALdom2 & %VALLP2 &
      %SubLPN2NG2 & %LPl2 & %LTlb2ub2))".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn2 γr2 γp2 γgn2 lb2 ub2. clear EQgname. iClear "Hγg'".

    iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tnf") as %INnfnodes2.
    iDestruct (big_sepS_delete with "Hnodes2") as "[H Hnodes2]"; [exact INnfnodes2|].
    iDestruct "H" as (γl2 γls2 El2 omol2 mol2 keyv2 dval2 Vb2 Vk2 genk2 γw2)
      "(Ml2● & omol2↦ & #HMl2 & #HMl2₁ & %COND_dval2 & Hγw2 & #Tγl2 & RESl2 & #Linkl2 & LastLinkl2)".
    iDestruct (NodeTracked'_agree_1 with "Tnf Tγl2") as %<-. iClear "Tγl2".
    iDestruct (meta_agree with "HMl1 HMl2") as %[<- <-]%pair_inj. iClear "HMl2".
    iDestruct (meta_agree with "HMl1₁ HMl2₁") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMl2₁".
    iDestruct (mono_list_lb_own_get with "Hγw2") as "#Hγw2◯".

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

    iDestruct "⊒Mnf" as (iMnf) "[⊒iMnf COND_iMnf]".
    wp_apply (append_only_loc_acquire_read with "[$Ml2● $omol2↦ $⊒iMnf $⊒V1]"); [solve_ndisj|].
    iIntros (el2 genl2 vl2 Vl2 V2 eVl2 eVln2)
      "(Pures & Ml2● & _ & #UBl2 & #el2✓eVl2 & _ & _ & #⊒V2 & #⊒Mnf'@V2 & omol2↦)".
    iDestruct "Pures" as %(Eqgenl2 & eVl2EV & LeV1Vl2V2 & eVln2EV & eVln2SYNC).

    (* Close the invariant *)
    iDestruct (big_sepS_delete_2 with "[Hγw2 RESl2 LastLinkl2 Ml2● omol2↦] Hnodes2") as "Hnodes2".
    { repeat iExists _. iFrame "Ml2● omol2↦ HMl1 HMl1₁ RESl2 Tnf".
      rewrite omo_insert_r_write_op. iFrame "Hγw2 Linkl2 LastLinkl2". done. }
    iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 HkN2 HLP2 HLnode2 Hnodes2 Hγgn2]") as "_".
    { repeat iExists _. iFrame "∗#". done. }

    (* Prepare loop invariant *)
    rewrite decide_True; [|lia].
    iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact Eqgenl2|].
    iDestruct "H" as (????????) "(EINFO & ⊒el2@Vl2 & [%EV _] & _ & HMnode'₁ & Tnode' &
      el2↦ₗγl' & [%LeVk'Vl2 %LTkeyv1keyv'] & _)".
    iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
    rewrite eVl2EV in EV. inversion EV. subst vl2 Vm. clear EV.

    iModIntro. wp_pures. wp_write.

    set p' := p ++ [Link γnf el2].
    set Ln' := Ln ++ [(nf, keyv1)].
    iAssert (HHSLoopInv γr γgn γk γko γh p' M eh l lc lb keyv)%I with "[PATH✓ lc↦ lc₁↦ M⊢Mnf]" as "LInv".
    { repeat iExists _. iFrame "lc↦ lc₁↦". rewrite app_length /= Nat.add_sub.

      iExists (Link γnf el2),(Link γnf el2),eVl2,eVl2,tval,tval,Ln',keyv1.
      iFrame "el2✓eVl2". iSplitL.
      { iDestruct (view_at_elim with "⊒V1 PATH✓") as "(#H1 & #H2 & #H3)". iSplitL; last iSplitL.
        - iApply (PathConsistency_snoc with "H1"); [done|]. iFrame "lif↦ₗγnf".
        - iApply big_sepL_snoc. iFrame "H2". iExists _. iFrame "M⊢Mnf". simpl.
          iApply big_sepS_forall. iIntros (e eMnf).
          iDestruct (big_sepS_elem_of with "COND_iMnf") as "H"; [exact eMnf|].
          iDestruct "H" as (e') "[e=e' %e'iMnf]".
          iDestruct (big_sepS_elem_of with "UBl2") as "e'≤e0"; [exact e'iMnf|].
          iApply (OmoEq_Le_trans with "e=e' e'≤e0").
        - iApply big_sepL2_snoc. iFrame "H3".
          repeat iExists _. iFrame "el2✓eVl2". rewrite eVl2EV /=. iSplit; last iSplit.
          + repeat iExists _. iFrame "Tnf HMl1 Hγw2◯". iPureIntro. rewrite elem_of_list_lookup. by eexists.
          + iDestruct (view_at_mono_2 _ V2 with "⊒el2@Vl2") as "⊒el2@V2"; [solve_lat|].
            iDestruct (view_at_elim with "⊒V2 ⊒el2@V2") as "⊒el2".
            iExists {[el2]}. iFrame "⊒el2". iApply big_sepS_singleton.
            iExists el2. iSplitL; [|iPureIntro; set_solver-].
            iApply (OmoEq_get_from_Einfo with "el2✓eVl2").
          + iApply monPred_in_mono; [|iFrame "⊒V2"]. simpl. solve_lat. }
      iFrame "Tnf". iSplit. { iPureIntro. rewrite lookup_app_l; [done|lia]. }
      iSplit. { iExists _. iFrame "Tnode' el2↦ₗγl'". }
      iSplit; last iSplit; last iSplit; last iSplit; last iSplit.
      - iPureIntro. rewrite lookup_app_1_eq EQLn lookup_app_1_eq eVl2EV last_snoc. done.
      - iPureIntro. rewrite !app_length /=. split; [|lia]. rewrite lookup_app_l; [done|lia].
      - iIntros (?????). des. apply lookup_lt_Some in H1 as LTi. rewrite app_length /= in LTi.
        destruct (decide (i = length p - 1)) as [->|NEQi].
        + rewrite !lookup_app_l in H H0; try lia. rewrite Nat.sub_add in H1; [|lia].
          rewrite -last_lookup' LASTp in H. inversion H. subst li. clear H.
          rewrite EQLn lookup_app_1_eq in H1. inversion H1. subst lz'. clear H1.
          iExists _,_. iFrame "lif✓eVlf". iPureIntro. rewrite eVlfEV. done.
        + rewrite !lookup_app_l in H H0 H1; try lia. iApply ("Ln✓" $! i li lz lz'). done.
      - iIntros (i lz lz' Hi HSi). apply lookup_lt_Some in HSi as LTi. rewrite app_length /= in LTi.
        destruct (decide (i = length Ln - 1)) as [->|NEQi].
        + rewrite lookup_app_l in Hi; [|lia]. rewrite Nat.sub_add in HSi; [|lia].
          rewrite lookup_app_1_eq in HSi. inversion HSi. subst lz'. clear HSi.
          des. rewrite fmap_last last_lookup' Hi in LTLASTLnkeyv1. inversion LTLASTLnkeyv1. subst zf. clear LTLASTLnkeyv1.
          iPureIntro. simpl. lia.
        + iPureIntro. rewrite !lookup_app_l in Hi HSi; [|lia|lia]. eapply INCLLn; try done.
      - iApply big_sepL_snoc. iFrame "HMLn". iExists _,_. iFrame "HMl1₁".
      - iClear "∗#". do 2 (rewrite drop_ge; [|rewrite app_length /=;lia]). by iApply big_sepL2_nil. }

    iDestruct (view_at_intro_incl with "LInv ⊒V2") as (V2') "(#⊒V2' & %LeV2V2' & LInv@V2')".
    iDestruct (view_at_mono_2 _ V2' with "⊒Mh0@V1") as "⊒Mh0@V2'"; [solve_lat|].
    iDestruct (view_at_mono_2 _ V2' with "⊒M@V1") as "⊒M@V2'"; [solve_lat|].
    iApply ("IH" $! p' V2' with "[] [] HΦ LInv@V2' ⊒V2' ⊒Mh0@V2' ⊒M@V2'");
    iPureIntro; solve_lat. }

  (* Current node has a key value not smaller than our goal. Stop the iteration here *)
  destruct (decide (keyv1 = keyv)) as [->|NEQkeyv1keyv].
  - (* We have keyv = keyv1. Now perform tag check *)
    iModIntro. wp_pures. rewrite bool_decide_false; [|lia].
    wp_pures. rewrite bool_decide_true; [|lia].
    wp_pures. rewrite shift_0. wp_bind (!ᵃᶜ _)%E.

    (* Inv access 3 *)
    iInv "HInv" as ">H" "Hclose".
    iDestruct "H" as (γkn3 γr3 γp3 γgn3 lb3 ub3 kN3 nodes3 LP3 LPN3) "(%NG3 & Hγg' & Hγr3 &
      Hγkn3 & Hγp3 & Hγgn3 & HkN3 & Hnodes3 & HLP3 & HLnode3 & #TNG3 & (%VALdom3 & %VALLP3 &
      %SubLPN3NG3 & %LPl3 & %LTlb3ub3))".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn3 γr3 γp3 γgn3 lb3 ub3. clear EQgname. iClear "Hγg'".

    (* Apply `traverse_step_pre` on the head location before acquire read *)
    have keyvkN3 : keyv ∈ dom kN3 by apply VALdom3.
    rewrite elem_of_dom in keyvkN3. destruct keyvkN3 as [x kN3keyv].
    iDestruct (big_sepM_lookup_acc with "HkN3") as "[H HkN3]"; [exact kN3keyv|].
    iDestruct "H" as (???? E3 omo3 ES3 GL3) "(-> & #keyv↪γ' & Mkeyv● & OEI3 & %COND_ES3 & H)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
    inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".

    iDestruct (OmoAuth_OmoEview with "Mkeyv● ⊒M") as %VAL_M_E3.
    iDestruct (traverse_step_pre with "OEI3 ⊒M ⊒Mnf0") as (Mnf) "(%SubMnf0Mnf & #⊒Mnf & #M⊢Mnf)".
    { rewrite elem_of_subseteq. intros e eM.
      apply VAL_M_E3 in eM as E3e. rewrite -COND_ES3 in E3e. done. }
    iDestruct ("HkN3" with "[Mkeyv● OEI3 H]") as "HkN3".
    { repeat iExists _. iFrame "Mkeyv● keyv↪γ OEI3 H". iPureIntro. split_and!; try done. }

    iDestruct (ReachableInv_NodeTracked' with "Hγr3 Tnf") as %nfnodes3.
    iDestruct (big_sepS_delete with "Hnodes3") as "[H Hnodes3]"; [exact nfnodes3|].
    iDestruct "H" as (γl3 γls3 El3 omol3 mol3 keyv3 dval3 Vb3 Vk3 genk3 γw3)
      "(Ml3● & omol3↦ & #HMl3 & #HMl3₁ & %COND_dval3 & Hγw3 & #Tγl3 & RESl3 & #Linkl3 & LastLinkl3)".
    iDestruct (NodeTracked'_agree_1 with "Tnf Tγl3") as %<-. iClear "Tγl3".
    iDestruct (meta_agree with "HMl1 HMl3") as %[<- <-]%pair_inj. iClear "HMl3".
    iDestruct (meta_agree with "HMl1₁ HMl3₁") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMl3₁".
    iDestruct (mono_list_lb_own_get with "Hγw3") as "#Hγw3◯".
    rewrite decide_True; [|lia].

    iDestruct "⊒Mnf" as (iMnf) "[⊒iMnf COND_iMnf]".
    wp_apply (append_only_loc_acquire_read with "[$Ml3● $omol3↦ $⊒iMnf $⊒V1]"); [solve_ndisj|].
    iIntros (el3 genl3 vl3 Vl3 V3 eVl3 eVln3)
      "(Pures & Ml3● & _ & #UBl3 & #el3✓eVl3 & _ & #el3=eln3 & #⊒V3 & #⊒Mnf'@V3 & omol3↦)".
    iDestruct "Pures" as %(Eqgenl3 & eVl3EV & LeV1Vl3V3 & eVln1EV & eVln1SYNC).

    iDestruct (NodeResource_dup with "RESl3") as "[RESl3 RESl3']".
    iDestruct (big_sepS_delete_2 with "[Ml3● omol3↦ Hγw3 RESl3' LastLinkl3] Hnodes3") as "Hnodes3".
    { repeat iExists _. iFrame "Ml3● omol3↦". rewrite omo_insert_r_write_op.
      iFrame "Hγw3 RESl3' LastLinkl3 HMl1 HMl1₁ Tnf". rewrite decide_True; [|lia]. iFrame "Linkl3". done. }

    iDestruct (big_sepL_lookup with "Linkl3") as "H"; [exact Eqgenl3|].
    iDestruct "H" as (????????) "(EINFO & _ & [%EV _] & _)".
    iDestruct (OmoEinfo_agree with "el3✓eVl3 EINFO") as %<-. iClear "EINFO".
    rewrite eVl3EV in EV. inversion EV. subst vl3 Vm. clear EV Vk' keyv' γl'.

    (* Get the postcondition *)
    iDestruct (harris_find_post_get V1 V3 genl3 _ false _ _ _ _ _ _ _ _ (length p - 1) with "[PATH✓] ⊒V3
      ⊒M ⊒Mh0 [] keyv↪γ Hγr3 HkN3 Hnodes3 [] Hγw3◯ Tnf el3✓eVl3 M⊢Mnf [] HMl1 HMl1₁ RESl3 [] HMl₁") as "#Post".
    { solve_lat. } { rewrite eVl3EV. done. } { solve_lat. } { rewrite decide_True; [|lia]. solve_lat. }
    { lia. } { lia. } { done. } { done. } { lia. }
    { iExists lif,lif,eVlf,eVlf,tvalf,tvalf. iExists Ln,zp. iFrame "PATH✓ lif✓eVlf Tnp Ln✓ LDLn HMLn".
      iApply view_at_objective_iff. iSplit; [done|]. iSplit. { iExists _. iFrame "Tnf lif↦ₗγnf". }
      iPureIntro. split_and!; try done. rewrite -last_lookup'. done. }
    { iExists _. iFrame "⊒Mnf'@V3".
      iApply view_at_objective_iff. iApply big_sepS_singleton.
      iDestruct (big_sepS_elem_of _ _ 0 with "COND_iMnf") as "H"; [set_solver|].
      iDestruct "H" as (?) "[EQ %IN]". iExists _ . iFrame "EQ". iPureIntro. set_solver +IN. }
    { rewrite decide_True; [|lia]. iFrame "Linkl3". }
    { iApply big_sepS_forall. iIntros (e eMnf).
      iDestruct (big_sepS_elem_of with "COND_iMnf") as "H"; [exact eMnf|].
      iDestruct "H" as (e') "[e=e' %e'iMnf]".
      iDestruct (big_sepS_elem_of with "UBl3") as "e'≤e0"; [exact e'iMnf|].
      iApply (OmoEq_Le_trans with "e=e' e'≤e0"). }
    { iExists {[length El3]}. iSplitL.
      - iApply (OmoEview_mono_obj with "⊒Mnf'@V3"); set_solver-.
      - iApply view_at_objective_iff. iApply big_sepS_singleton.
        iExists _. iFrame "el3=eln3". iPureIntro. set_solver-. }

    (* Close the invariant *)
    iMod ("Hclose" with "[Hγr3 Hγkn3 Hγp3 HkN3 HLP3 HLnode3 Hnodes3 Hγgn3]") as "_".
    { repeat iExists _. iFrame "∗#". done. }

    iModIntro. wp_pures.
    iDestruct (view_at_elim with "⊒V1 lc↦") as "lc↦".
    destruct (decide (tval = 0%Z)) as [->|NEQtval].
    + simpl. iEval (rewrite decide_True; [|lia]) in "Post".
      iDestruct "Post" as (????????) "(H1 & H2 & H3 & H4 & % & CASE)".
      iApply ("HΦ" $! (Some dval1)). simpl. iFrame "⊒V3 lc↦ lc₁↦ H1 H2 H3 H4 CASE". iSplit.
      * repeat iExists _. iFrame "Hγg HInv Tl Iγh HMl₁ ⊒Mh0@V1 ⊒M@V1 keyv↪γ". iSplitL; [|done].
        iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. solve_lat.
      * iPureIntro. des. split_and!; try done.
        clear -LeV0V1 LeV1Vl3V3. solve_lat.
    + rewrite bool_decide_false; [|lia]. iEval (rewrite decide_False; [|lia]) in "Post".
      iDestruct "Post" as (????????) "(H1 & H2 & H3 & H4 & % & _)".
      iApply ("HΦ" $! None). simpl. iFrame "⊒V3 lc↦ lc₁↦ H1 H2 H3 H4". iSplit.
      * repeat iExists _. iFrame "Hγg HInv Tl Iγh HMl₁ ⊒Mh0@V1 ⊒M@V1 keyv↪γ". iSplitL; [|done].
        iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. solve_lat.
      * iPureIntro. des. split_and!; try done.
        clear -LeV0V1 LeV1Vl3V3. solve_lat.
  - (* This case is when keyv < keyv1. We terminate immediately without tag check *)

    (* Inv access 3 *)
    iInv "HInv" as ">H" "Hclose".
    iDestruct "H" as (γkn3 γr3 γp3 γgn3 lb3 ub3 kN3 nodes3 LP3 LPN3) "(%NG3 & Hγg' & Hγr3 &
      Hγkn3 & Hγp3 & Hγgn3 & HkN3 & Hnodes3 & HLP3 & HLnode3 & #TNG3 & (%VALdom3 & %VALLP3 &
      %SubLPN3NG3 & %LPl3 & %LTlb3ub3))".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn3 γr3 γp3 γgn3 lb3 ub3. clear EQgname. iClear "Hγg'".

    have keyvkN3 : keyv ∈ dom kN3 by apply VALdom3.
    rewrite elem_of_dom in keyvkN3. destruct keyvkN3 as [x kN3keyv].
    iDestruct (big_sepM_lookup_acc with "HkN3") as "[H HkN3]"; [exact kN3keyv|].
    iDestruct "H" as (???? E3 omo3 ES3 GL3) "(-> & #keyv↪γ' & Mkeyv● & OEI3 & %COND_ES3 & H)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
    inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".

    iCombine "⊒M ⊒Mnf0" as "RES".
    iDestruct (view_at_intro_incl with "RES ⊒V1") as (V2) "(#⊒V2 & %LeV1V2 & [#⊒M@V2 #⊒Mnf0@V2])".
    iClear "RES".

    iDestruct (OmoAuth_OmoEview with "Mkeyv● ⊒M") as %VAL_M_E3.
    iAssert (@{V2} ∃ Mnf, ⌜ {[0]} ⊆ Mnf ⌝ ∗ SeenEdges γnf Mnf ∗ Matched γko γnf M Mnf)%I
      with "[-]" as (Mnf) "(%SubMnf0Mnf & #⊒Mnf@V2 & #M⊢Mnf)".
    { iDestruct (view_at_objective_iff _ V2 with "OEI3") as "OEI3".
      iCombine "OEI3 ⊒M@V2 ⊒Mnf0@V2" as "RES".
      iApply (view_at_mono with "RES"); [done|].
      iIntros "(OEI3 & #⊒M & #⊒Mnf0)".
      iDestruct (traverse_step_pre with "OEI3 ⊒M ⊒Mnf0") as (Mnf) "(%SubMnf0Mnf & #⊒Mnf & #M⊢Mnf)".
      { rewrite elem_of_subseteq. intros e eM.
        apply VAL_M_E3 in eM as E3e. rewrite -COND_ES3 in E3e. done. }
      iExists _. iFrame "⊒Mnf M⊢Mnf". iPureIntro. done. }
    rewrite !view_at_objective_iff.

    iDestruct ("HkN3" with "[Mkeyv● OEI3 H]") as "HkN3".
    { repeat iExists _. iFrame "Mkeyv● keyv↪γ OEI3 H". iPureIntro. split_and!; try done. }

    iDestruct "⊒Mnf@V2" as (iMnf) "[⊒iMnf@V2 COND_iMnf]". rewrite !view_at_objective_iff.
    iDestruct (OmoEview_latest_elem_obj with "⊒iMnf@V2") as (enf) "[UBenf %enfiMnf]".
    iDestruct (ReachableInv_NodeTracked' with "Hγr3 Tnf") as %nfnodes3.
    iDestruct (big_sepS_delete with "Hnodes3") as "[H Hnodes3]"; [exact nfnodes3|].
    iDestruct "H" as (γl3 γls3 El3 omol3 mol3 keyv3 dval3 Vb3 Vk3 genk3 γw3)
      "(Ml3● & omol3↦ & #HMl3 & #HMl3₁ & %COND_dval3 & Hγw3 & #Tγl3 & RESl3 & #Linkl3 & LastLinkl3)".
    iDestruct (NodeTracked'_agree_1 with "Tnf Tγl3") as %<-. iClear "Tγl3".
    iDestruct (meta_agree with "HMl1 HMl3") as %[<- <-]%pair_inj. iClear "HMl3".
    iDestruct (meta_agree with "HMl1₁ HMl3₁") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMl3₁".
    iDestruct (mono_list_lb_own_get with "Hγw3") as "#Hγw3◯".

    iDestruct (OmoAuth_Linearizable with "Ml3●") as %OMO_GOODl3.
    iDestruct (OmoAuth_OmoEview_obj with "Ml3● ⊒iMnf@V2") as %VALmnf.
    apply VALmnf in enfiMnf as Henf.
    eapply lookup_omo_surjective in Henf as H; [|done]. destruct H as [eidx Heidx].
    have [el3 Hel3] : is_Some (lookup_omo omol3 (wr_event (gen_of eidx))).
    { rewrite /lookup_omo lookup_lt_is_Some fmap_length.
      apply lookup_omo_lt_Some in Heidx. done. }
    eapply lookup_omo_event_valid in Hel3 as Hel3'; [|done].
    iDestruct (OmoEinfo_get' with "Ml3●") as (eVl3) "#el3✓eVl3"; [exact Hel3'|].
    rewrite lookup_omo_wr_event in Hel3.

    iAssert (OmoEq γnf enf el3)%I with "[-]" as "#enf=el3".
    { rewrite -lookup_omo_wr_event in Hel3. iApply (OmoEq_get with "Ml3●"); try done. }

    iDestruct (NodeResource_dup with "RESl3") as "[RESl3 RESl3']".
    iDestruct (big_sepS_delete_2 with "[Ml3● omol3↦ Hγw3 RESl3' LastLinkl3] Hnodes3") as "Hnodes3".
    { repeat iExists _. iFrame "Ml3● omol3↦ Hγw3 RESl3' LastLinkl3 Linkl3 HMl1 HMl1₁ Tnf". done. }

    iAssert (∃ oloc tval3 Vl3, ⌜ loc_event_msg eVl3.(type) = (#(oloc &ₜ tval3), Vl3) ⌝)%I
      with "[-]" as (???) "%eVl3EV".
    { destruct (decide (keyv1 ≠ ub)).
      - iDestruct (big_sepL_lookup with "Linkl3") as "H"; [exact Hel3|].
        iDestruct "H" as (????????) "(EINFO & _ & [%EV _] & _)".
        iDestruct (OmoEinfo_agree with "el3✓eVl3 EINFO") as %<-.
        iExists _,_,_. iPureIntro. rewrite EV. done.
      - iDestruct "Linkl3" as (?) "[EINFO [%Hwr %EV]]".
        rewrite Hwr in Hel3. destruct (gen_of eidx); [|done]. inversion Hel3. subst el3. clear Hel3.
        iDestruct (OmoEinfo_agree with "el3✓eVl3 EINFO") as %<-. iClear "EINFO".
        iExists _,_,_. iPureIntro. rewrite EV. done. }

    (* Get the postcondition *)
    iDestruct (harris_find_post_get V1 V2 (gen_of eidx) _ false _ _ _ _ _ _ _ _ (length p - 1) with "[PATH✓] ⊒V2 ⊒M
      ⊒Mh0 ⊒Mnf0@V2 keyv↪γ Hγr3 HkN3 Hnodes3 Linkl3 Hγw3◯ Tnf el3✓eVl3 M⊢Mnf [] HMl1 HMl1₁ RESl3 [] HMl₁") as "#Post".
    { solve_lat. } { rewrite eVl3EV. done. } { solve_lat. } { rewrite decide_False; [|done]. done. }
    { lia. } { lia. } { done. } { done. } { lia. }
    { iExists lif,lif,eVlf,eVlf,tvalf,tvalf. iExists Ln,zp. iFrame "PATH✓ lif✓eVlf Tnp Ln✓ LDLn HMLn".
      iApply view_at_objective_iff. iSplit; [done|]. iSplit. { iExists _. iFrame "Tnf lif↦ₗγnf". }
      iPureIntro. split_and!; try done. rewrite -last_lookup'. done. }
    { iApply big_sepS_forall. iIntros (e eMnf).
      iDestruct (big_sepS_elem_of with "COND_iMnf") as "H"; [exact eMnf|].
      iDestruct "H" as (e') "[e=e' %e'iMnf]".
      iDestruct (big_sepS_elem_of with "UBenf") as "e'≤enf"; [exact e'iMnf|].
      iDestruct (OmoEq_Le_trans with "e=e' e'≤enf") as "e≤enf".
      iApply (OmoLe_Eq_trans with "e≤enf enf=el3"). }
    { iExists {[enf]}. iSplitL.
      - iApply (OmoEview_mono_obj with "⊒iMnf@V2"); set_solver.
      - iApply view_at_objective_iff. iApply big_sepS_singleton.
        iExists enf. iSplitL; [|iPureIntro; set_solver-].
        iApply (OmoEq_sym with "enf=el3"). }

    (* Close the invariant *)
    iMod ("Hclose" with "[Hγr3 Hγkn3 Hγp3 HkN3 HLP3 HLnode3 Hnodes3 Hγgn3]") as "_".
    { repeat iExists _. iFrame "∗#". done. }

    iModIntro. wp_pures.
    rewrite (bool_decide_false (keyv1 < keyv)%Z); [|lia].
    wp_pures. rewrite bool_decide_false; [|lia]. wp_pures.
    iEval (rewrite decide_False; [|lia]) in "Post".

    iDestruct (view_at_elim with "⊒V1 lc↦") as "lc↦".
    iDestruct "Post" as (????????) "(H1 & H2 & H3 & H4 & % & _)".
    iApply ("HΦ" $! None). simpl. iFrame "⊒V2 lc↦ lc₁↦ H1 H2 H3 H4". iSplit.
    + repeat iExists _. iFrame "Hγg HInv Tl Iγh HMl₁ ⊒Mh0@V1 ⊒M@V1 keyv↪γ". iSplitL; [|done].
      iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. solve_lat.
    + iPureIntro. des. split_and!; try done. solve_lat.
Qed.

End Harris_herlihy_shavit_find.
