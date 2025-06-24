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

Section Harris_delete.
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

Lemma harris_delete_spec (hfind : val) :
  harris_find_spec_weak' hfind →
  harris_delete_spec' (code_harris_operations.harris_delete hfind) Key SeenKey.
Proof.
  intros hfind_spec N DISJ l tid γg V0 M keyv. iIntros "#⊒V0 #SeenKey" (Φ) "AU".

  iDestruct "SeenKey" as (γkn γr γp γgn lb ub γkeyv γskeyv γkeyvo γkeyvg) "(%γh & %Vkl & Hγg &
    keyv↪γ & ⊒M & HInv & Tγh & Iγh & HMl₁ & ⊒Mh0 & ⊒Vkl & %CONDkeyv)".

  iLöb as "IH". wp_lam. wp_apply wp_new; [done|lia|done|].
  iIntros (c) "([†c|%] & c↦ & _)"; [|lia]. wp_pures.
  rewrite !own_loc_na_vec_cons shift_0. iDestruct "c↦" as "(c0↦ & c1↦ & _)".
  wp_write. wp_pures. rewrite -[Z.to_nat 1]/(1%nat) shift_0. wp_bind (!ᵃᶜ_)%E.

  (* Inv access 1 *)
  iInv "HInv" as ">H" "Hclose".
  iDestruct "H" as (γkn1 γr1 γp1 γgn1 lb1 ub1 kN1 nodes1 LP1 LPN1) "(%NG1 & Hγg' & Hγr1 &
    Hγkn1 & Hγp1 & Hγgn1 & HkN1 & Hnodes1 & HLP1 & HLnode1 & #TNG1 & (%VALdom1 & %VALLP1 &
    %SubLPN1NG1 & %LPl1 & %LTlb1ub1))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn1 γr1 γp1 γgn1 lb1 ub1. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr1 Tγh") as %INnodes1.
  iDestruct (big_sepS_elem_of_acc with "Hnodes1") as "[H Hnodes1]"; [exact INnodes1|].
  iDestruct "H" as (γl1 γls1 El1 omol1 mol1 keyv1 dval1 Vb1 Vk1 genk1 γw1)
    "(Ml1● & omol1↦ & #HMl & #HMl₁' & %COND_dval1 & Hγw1 & #Tγl1 & RESl & #Linkl & LastLinkl)".
  iDestruct (NodeTracked'_agree_1 with "Tγh Tγl1") as %<-. iClear "Tγl1".
  iDestruct (meta_agree with "HMl₁ HMl₁'") as %[[<- <-]%pair_inj ->]%pair_inj. iClear "HMl₁'".
  iDestruct (mono_list_lb_own_get with "Hγw1") as "#Hγw1◯".

  (* Apply `traverse_step_pre` on the head location before acquire read *)
  have keyvkN1 : keyv ∈ dom kN1 by apply VALdom1.
  rewrite elem_of_dom in keyvkN1. destruct keyvkN1 as [x kN1keyv].
  iDestruct (big_sepM_lookup_acc with "HkN1") as "[H HkN1]"; [exact kN1keyv|].
  iDestruct "H" as (???? E1 omo1 ES1 GL1) "(-> & #keyv↪γ' & Mkeyv● & OEI1 & %COND_ES1 & H)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".

  iDestruct (OmoAuth_OmoEview with "Mkeyv● ⊒M") as %VAL_M_E1.
  iDestruct (traverse_step_pre with "OEI1 ⊒M ⊒Mh0") as (Mh1) "(%SubMh0Mh1 & #⊒Mh1 & #M⊢Mh1)".
  { rewrite elem_of_subseteq. intros e eM.
    apply VAL_M_E1 in eM as E1e. rewrite -COND_ES1 in E1e. done. }
  iDestruct ("HkN1" with "[Mkeyv● OEI1 H]") as "HkN1".
  { repeat iExists _. iFrame "Mkeyv● keyv↪γ OEI1 H". iPureIntro. split_and!; try done. }

  iPoseProof "⊒Mh1" as (iMh1) "[⊒iMh1 COND_iMh1]".
  wp_apply (append_only_loc_acquire_read with "[$Ml1● $omol1↦ $⊒iMh1 $⊒V0]"); [solve_ndisj|].
  iIntros (el1 genl1 vl1 Vl1 V1 eVl1 eVln1)
    "(Pures & Ml1● & _ & #UBl1 & #el1✓eVl1 & _ & _ & #⊒V1 & #⊒Ml1'@V1 & omol1↦)".
  iDestruct "Pures" as %(Eqgenl1 & eVl1EV & LeV0Vl1V1 & eVln1EV & eVln1SYNC).

  (* Set up precondition for `hfind` function *)
  iAssert (∃ nl, HLoopInvInternal [Link γh el1] 0 γr γgn γkeyv γkeyvo γh M el1 l lb keyv l nl nl ∗
    ⌜ vl1 = #nl ⌝)%I with "[-]" as (nl) "[#LInv ->]".
  { rewrite decide_True; [|lia].
    iDestruct (big_sepL_lookup with "Linkl") as "H"; [exact Eqgenl1|].
    iDestruct "H" as (????????) "(EINFO & ⊒el1@Vl1 & [%EV _] & _ & HMnode'₁ & Tnode' & el1↦ₗγl' & _)".
    iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
    rewrite eVl1EV in EV. inversion EV. subst vl1 Vm. clear EV.

    destruct (decide (tval = 0%Z)) as [->|NEQtval]; last first.
    { iDestruct (logical_deletion_last_message _ _ _ _ _ _ ub _ lb with "Hγw1 [] el1✓eVl1") as %LAST.
      { rewrite elem_of_list_lookup. by eexists. } { by rewrite eVl1EV. } { done. }
      { rewrite decide_True; [|lia]. iFrame "Linkl". }

      iDestruct "LastLinkl" as (????) "(#EINFO & [%LAST' %EV] & CASE)".
      rewrite LAST in LAST'. inversion LAST'. subst elf. clear LAST'.
      iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
      rewrite eVl1EV in EV. inversion EV. subst oloc tval0. clear EV.
      rewrite decide_False; [|lia]. iDestruct "CASE" as %?. done. }

    iExists _. iSplit; [|done].
    iExists (Link γh el1),(Link γh el1),eVl1,eVl1,0%Z,0%Z,[(l,lb)],lb. iSplitR.
    { iSplitR; [iSplitL|iSplitL].
      - iExists _. iSplit; [done|]. iFrame "Iγh".
      - iIntros (????). des. by destruct i.
      - iApply big_sepL_singleton. iExists _. iFrame "M⊢Mh1". simpl.
        iApply big_sepS_forall. iIntros (e eMh1).
        iDestruct (big_sepS_elem_of with "COND_iMh1") as "H"; [exact eMh1|].
        iDestruct "H" as (e') "[e=e' %e'iMh1]".
        iDestruct (big_sepS_elem_of with "UBl1") as "e'≤el1"; [exact e'iMh1|].
        iApply (OmoEq_Le_trans with "e=e' e'≤el1").
      - iApply big_sepL2_singleton. iExists _. iFrame "el1✓eVl1". rewrite eVl1EV /=. iSplit; last iSplit.
        + iExists _,_,_. iFrame "Tγh HMl Hγw1◯". iPureIntro. rewrite elem_of_list_lookup. by eexists.
        + iDestruct (view_at_mono_2 _ V1 with "⊒el1@Vl1") as "⊒el1@V1"; [solve_lat|].
          iDestruct (view_at_elim with "⊒V1 ⊒el1@V1") as "⊒el1".
          iExists _. iFrame "⊒el1". iApply big_sepS_singleton.
          iExists el1. iSplitL; [|iPureIntro; set_solver-].
          iApply (OmoEq_get_from_Einfo with "el1✓eVl1").
        + iApply (monPred_in_mono with "⊒V1"). simpl. solve_lat. }
    iSplit; [done|]. iFrame "el1✓eVl1 Tγh".
    iSplit. { iExists _. iFrame "Tnode' el1↦ₗγl'". }
    rewrite eVl1EV /=. iSplit; last iSplit; last iSplit; last iSplit; last iSplit; try done.
    - iPureIntro. split_and!; try done. lia.
    - iIntros (?????). des. by destruct i.
    - iIntros (i????). by destruct i.
    - iSplit; [|done]. iExists _,_. iFrame "HMl₁". }

  iDestruct ("Hnodes1" with "[Ml1● omol1↦ Hγw1 RESl Linkl LastLinkl]") as "Hnodes1".
  { repeat iExists _. iFrame "Ml1● omol1↦ HMl HMl₁ Tγh RESl".
    rewrite omo_insert_r_write_op decide_True; [|lia]. iFrame "Linkl". iFrame. done. }

  iMod ("Hclose" with "[Hγr1 Hγkn1 Hγp1 HkN1 HLP1 Hnodes1 HLnode1 Hγgn1]") as "_".
  { repeat iExists _. iFrame "∗#%". iPureIntro. split_and!; try done. }

  iModIntro. wp_write.
  wp_apply (hfind_spec N with "⊒V1 [] Hγg [] Tγh el1✓eVl1 [$c0↦ $c1↦ $LInv]"); try done.
  { lia. } { lia. } { rewrite eVl1EV. done. } { repeat iExists _. iFrame "HMl₁". iFrame "∗#%". }
  iIntros (od2 V2 omok2 stlistk2 genk2 node2 node2' γkeyvgl).
  iIntros (GL2 links2 li2 Vstk2) "(#⊒V2 & #SeenKey@V2 & c0↦ & c1↦ & #STk2◯ & #GL2◯ & #links2◯ &
    [#⊒Ili2@V2 #⊒li2@V2] & (%Hgenk2 & %UBgenk2 & %LeV1V2 & %LeVstk2V2 & %GL2genk2 & %li2links2) & Hb2)".
  iClear "Linkl".

  iAssert (@{V2} OmoEview γkeyv M)%I with "[]" as "#⊒M@V2".
  { iDestruct "SeenKey@V2" as (??????????) "(%&%& Hγg' & keyv↪γ' & ⊒M@V2 & _)".
    rewrite !view_at_objective_iff.
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L.
    inversion EQgname. subst γkn0 γr0 γp0 γgn0 lb0 ub0. clear EQgname. iClear "Hγg'".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
    inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".
    iFrame "⊒M@V2". }

  wp_pures. rewrite shift_0. wp_read. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_let.
  wp_apply (wp_delete _ _ _ _ [ #node2; #node2'] with "[c0↦ c1↦ †c]"); [solve_ndisj|simpl;lia|..].
  { rewrite -[Z.to_nat 2]/(2%nat) /=. iSplitR "†c"; [|by iLeft].
    rewrite own_loc_na_vec_cons own_loc_na_vec_singleton. iFrame. }

  iIntros "_". destruct od2 as [dnode2'|]; last first.
  { (* Cannot find `keyv`. Commit failing lookup event *)
    wp_apply wp_fupd. wp_pures.

    (* Inv access 2 *)
    iInv "HInv" as ">H" "Hclose".
    iDestruct "H" as (γkn2 γr2 γp2 γgn2 lb2 ub2 kN2 nodes2 LP2 LPN2) "(%NG2 & Hγg' & Hγr2 &
      Hγkn2 & Hγp2 & Hγgn2 & HkN2 & Hnodes2 & HLP2 & HLnode2 & #TNG2 & (%VALdom2 & %VALLP2 &
      %SubLPN2NG2 & %LPl2 & %LTlb2ub2))".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn2 γr2 γp2 γgn2 lb2 ub2. clear EQgname. iClear "Hγg'".

    have keyvkN2 : keyv ∈ dom kN2 by apply VALdom2.
    rewrite elem_of_dom in keyvkN2. destruct keyvkN2 as [x kN2keyv].
    iDestruct (big_sepM_lookup_acc with "HkN2") as "[H HkN2]"; [exact kN2keyv|].
    iDestruct "H" as (???? Ek2' omok2' ES2 GL2') "(-> & #keyv↪γ' & Mkeyv● & OEI2 & %COND_ES2 &
      GL2'● & CESB2 & #OEC2)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
    inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".

    iMod "AU" as (?) "[H [_ Commit]]".
    iDestruct "H" as (????????????) "(Hγg' & keyv↪γ' & Mkeyv●')".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn0 γr0 γp0 γgn0 lb0 ub0. clear EQgname. iClear "Hγg'".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
    inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".
    iDestruct (OmoAuth_agree with "Mkeyv● Mkeyv●'") as %(_ & <- & <- & <-).
    iCombine "Mkeyv● Mkeyv●'" as "Mkeyv●".
    iDestruct (OmoAuth_Linearizable with "Mkeyv●") as %OMO_GOODk2'.
    apply omo_stlist_length in OMO_GOODk2' as EQlenSTk2'.

    set opId := length Ek2'.
    set M' := {[opId]} ∪ M.
    set eVop := mkOmoEvent (Lookup None) V2 M'.

    iDestruct (OmoAuth_OmoSnapStates with "Mkeyv● STk2◯") as %[LEomok2 LEstlistk2].
    iMod (OmoAuth_insert_ro_gen_no_Token with "Mkeyv● ⊒M@V2 []")
      as "(Mkeyv● & #⊒M'@V2 & _ & #opId✓eVop & RCOMMIT)".
    { have ? : step opId eVop (None, Vstk2) (None, Vstk2).
      { apply per_key_step_Lookup; try done. }

      iPureIntro. split_and!; try done.
      - eapply prefix_lookup_Some; try done.
      - rewrite /OmoUBgen. intros. rewrite /OmoUBgen in UBgenk2.
        apply UBgenk2 in H as [eidx [Heidx LT]]. exists eidx.
        split; [|done]. eapply lookup_omo_mono; try done. }
    iDestruct (OmoHbToken_finish with "Mkeyv●") as "[Mkeyv● Mkeyv●']".

    set Ek2'' := Ek2' ++ [eVop].
    set omok2'' := omo_insert_r omok2' genk2 opId.

    iMod (key_op_observed_link with "OEI2 opId✓eVop [$⊒Ili2@V2 $⊒li2@V2]") as "[OEI2 #OE_opId_li2]".
    { unfold not. intros H. apply COND_ES2 in H. rewrite lookup_lt_is_Some in H. lia. }
    iDestruct ("HkN2" with "[Mkeyv● GL2'● CESB2 OEI2]") as "HkN2".
    { repeat iExists _. iFrame. iFrame "keyv↪γ". iSplitL; last iSplitL; [iPureIntro;done|..].
      - iPureIntro. intros e. split.
        + intros eIN. rewrite elem_of_union elem_of_singleton in eIN.
          destruct eIN as [eIN | ->].
          * apply COND_ES2 in eIN. rewrite lookup_lt_is_Some in eIN.
            rewrite lookup_lt_is_Some app_length /=. lia.
          * rewrite lookup_lt_is_Some app_length /=. lia.
        + intros He. rewrite lookup_lt_is_Some app_length /= in He.
          destruct (decide (e = length Ek2')) as [->|NEQe].
          * set_solver-.
          * have He' : is_Some (Ek2' !! e) by rewrite lookup_lt_is_Some; lia.
            rewrite -COND_ES2 in He'. clear -He'. set_solver.
      - iIntros (e eidx Heidx).

        have [es Hes] : is_Some (omo_read_op omok2' !! genk2).
        { rewrite lookup_lt_is_Some -omo_read_op_length EQlenSTk2'.
          apply lookup_lt_Some in Hgenk2. apply prefix_length in LEstlistk2.
          have H : ∀ a b c, a < b → b ≤ c → a < c by lia. eapply H; try done. }
        specialize (lookup_omo_before_insert_r _ eidx _ _ opId Hes) as Hlookup.
        destruct (decide (eidx = ro_event genk2 (length es))) as [->|NEQ].
        + rewrite lookup_omo_ro_event omo_insert_r_read_op in Heidx.
          rewrite list_lookup_alter Hes /= lookup_app_1_eq in Heidx.
          inversion Heidx. subst e. clear Heidx.

          iDestruct (mono_list_idx_own_get with "GL2◯") as "GL@genk2"; [exact GL2genk2|].
          repeat iExists _. iFrame "GL@genk2 links2◯ OE_opId_li2".
          iPureIntro. done.
        + iApply "OEC2". iPureIntro. rewrite -Hlookup. done. }

    iMod ("Commit" $! 0%Z with "[$⊒V2 Mkeyv●' RCOMMIT]") as "HΦ".
    { iSplitR "RCOMMIT"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
      - repeat iExists _. iFrame "HMl₁ Tγh". iFrame "#".
        iDestruct (view_at_elim with "⊒V2 ⊒M'@V2") as "$". done.
      - iPureIntro. split; [|by right]. clear -LeV0Vl1V1 LeV1V2. solve_lat. }

    iMod ("Hclose" with "[-HΦ]") as "_".
    { repeat iExists _. iFrame "Hγg TNG2". iFrame. iPureIntro. done. }

    iModIntro. by iApply "HΦ". }

  (* Found an element, now try logical deletion *)
  wp_pures. rewrite shift_0. wp_bind (!ʳˡˣ _)%E.
  iDestruct "Hb2" as (γwk2 Vnode2') "(#HMnode2' & #HMnode2₁' & %LeVnode2'V2 & #Tnode2' & #⊒li2 & #Hnode2)".

  (* Inv access 2 *)
  iInv "HInv" as ">H" "Hclose".
  iDestruct "H" as (γkn2 γr2 γp2 γgn2 lb2 ub2 kN2 nodes2 LP2 LPN2) "(%NG2 & Hγg' & Hγr2 &
    Hγkn2 & Hγp2 & Hγgn2 & HkN2 & Hnodes2 & HLP2 & HLnode2 & #TNG2 & (%VALdom2 & %VALLP2 &
    %SubLPN2NG2 & %LPl2 & %LTlb2ub2))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn2 γr2 γp2 γgn2 lb2 ub2. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tnode2'") as %node2'nodes2.
  iDestruct (big_sepS_elem_of_acc with "Hnodes2") as "[H Hnodes2]"; [exact node2'nodes2|].
  iDestruct "H" as (γl2 γls2 El2 omol2 mol2 keyv2 dval2 Vb2 Vk2 genk2' γw2)
    "(Ml2● & omol2↦ & #HMl2 & #HMl2₁ & %COND_dnode2' & Hγw2 & #Tγl2 & RESl2 & Linkl2 & LastLinkl2)".
  iDestruct (NodeTracked'_agree_1 with "Tnode2' Tγl2") as %<-. iClear "Tγl2".
  iDestruct (meta_agree with "HMnode2' HMl2") as %[<- <-]%pair_inj. iClear "HMl2".
  iDestruct (meta_agree with "HMnode2₁' HMl2₁") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMl2₁".

  iDestruct "⊒li2" as (iMli2) "[⊒iMli2 COND_iMli2]".
  wp_apply (append_only_loc_relaxed_read with "[$Ml2● $omol2↦ $⊒iMli2 $⊒V2]"); [solve_ndisj|].
  iIntros (el2 genl2 vl2 Vl2 V2' eVl2 eVln2)
    "(Pures & Ml2● & _ & _ & #el2✓eVl2 & _ & _ & #⊒V2' & _ & #⊒iMli2'@V2' & omol2↦)".
  iDestruct "Pures" as %(Eqgenl2 & eVl2EV & LeV2V2' & eVln2EV & eVln2SYNC).

  rewrite decide_True; [|lia]. iDestruct "Linkl2" as "#Linkl2".
  iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact Eqgenl2|].
  iDestruct "H" as (eVl2' node2'' tval2 Vl2' γl2' keyv2' dval2' Vk2') "(el2✓eVl2' & _ & [%eVl2'EV %CASEtval2] & _)".
  iDestruct (OmoEinfo_agree with "el2✓eVl2 el2✓eVl2'") as %<-.
  rewrite eVl2EV in eVl2'EV. inversion eVl2'EV. subst vl2 Vl2'. clear eVl2'EV.
  iDestruct ("Hnodes2" with "[Ml2● omol2↦ Hγw2 RESl2 LastLinkl2]") as "Hnodes2".
  { repeat iExists _. iFrame "Ml2● omol2↦ Tnode2' RESl2 HMnode2' HMnode2₁'".
    rewrite omo_insert_r_write_op decide_True; [|lia]. iFrame "Hγw2 LastLinkl2 Linkl2". done. }

  iMod ("Hclose" with "[-AU]") as "_"; [by repeat iExists _; iFrame "∗#"|].
  iModIntro. destruct CASEtval2 as [-> | ->]; last first.
  { (* Read tag ≠ 0: try again *)
    wp_let. do 2 (wp_pure _). wp_if. iApply ("IH" with "AU"). }

  (* Read tag = 0 *)
  wp_pures. rewrite shift_0. wp_bind (casʳᵃ(_,_,_))%E.

  (* Inv access 3 *)
  iInv "HInv" as ">H" "Hclose".
  iDestruct "H" as (γkn3 γr3 γp3 γgn3 lb3 ub3 kN3 nodes3 LP3 LPN3) "(%NG3 & Hγg' & Hγr3 &
    Hγkn3 & Hγp3 & Hγgn3 & HkN3 & Hnodes3 & HLP3 & HLnode3 & #TNG3 & (%VALdom3 & %VALLP3 &
    %SubLPN3NG3 & %LPl3 & %LTlb3ub3))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn3 γr3 γp3 γgn3 lb3 ub3. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr3 Tnode2'") as %node2'nodes3.
  iDestruct (big_sepS_elem_of_acc with "Hnodes3") as "[H Hnodes3]"; [exact node2'nodes3|].
  iDestruct "H" as (γl3 γls3 El3 omol3 mol3 keyv3 dval3 Vb3 Vk3 genk3 γw3)
    "(Ml3● & omol3↦ & #HMl3 & #HMl3₁ & _ & Hγw3 & #Tγl3 & RESl3 & Linkl3 & LastLinkl3)".
  iDestruct (NodeTracked'_agree_1 with "Tnode2' Tγl3") as %<-. iClear "Tγl3".
  iDestruct (meta_agree with "HMnode2₁' HMl3₁") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMl3₁".
  iDestruct (meta_agree with "HMnode2' HMl3") as %[<- <-]%pair_inj. iClear "HMl3".
  iDestruct (OmoAuth_Linearizable with "Ml3●") as %OMO_GOODl3.
  iDestruct (OmoSnapOmo_get with "Ml3●") as "#Ml3◯".
  iDestruct (OmoAuth_omo_nonempty with "Ml3●") as %Nomol3.
  have NZomol3 : length omol3 ≠ 0 by destruct omol3.

  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅
    with "[$Ml3● $omol3↦ $⊒iMli2 $⊒V2']"); try done; [solve_ndisj|].
  iIntros (b3 el3 genl3 vl3 Vl3 V3 mol3' omol3' eVl3 eVln3)
    "(Pures & _ & #el3✓eVl3 & #eln3✓eVln3 & Ml3● & #⊒V3 & #⊒iMli2''@V3 & omol3↦ & CASE)".
  iDestruct "Pures" as %(Eqgenl3 & eVl3EV & LeV2'V3).
  iDestruct "CASE" as "[(Pures & _) | [Pures Vw3]]".
  { (* CAS failed, retry *)
    iDestruct "Pures" as %(-> & NEqvl3 & -> & Homol3 & eVln3EV & eVln3SYNC).
    iDestruct ("Hnodes3" with "[Ml3● omol3↦ Hγw3 RESl3 Linkl3 LastLinkl3]") as "Hnodes3".
    { repeat iExists _. iFrame "Ml3● omol3↦ HMnode2' HMnode2₁' Tnode2' RESl3".
      rewrite Homol3 omo_insert_r_write_op. iFrame "Hγw3 Linkl3 LastLinkl3". done. }

    iMod ("Hclose" with "[-AU]") as "_"; [by repeat iExists _; iFrame "∗#"|].
    iModIntro. wp_if. iApply ("IH" with "AU"). }

  (* CAS success: logical deletion success → commit `Delete` event *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "Vw3" as (Vw3 (Eqmol3 & Homol3 & eVln3EV & eVln3SYNC & LeVl3V3 &
    NEqVl3V3 & NLeV3Vl3 & NEqV2'V3 & ->)) "_".
  rewrite decide_True; [|lia]. iDestruct "Linkl3" as "#Linkl3".

  (* Prove that `node2'` (current node) is on the latest path from the head *)
  iDestruct "LastLinkl3" as (elf3 eVlf3 oloclf3 tvallf3) "(#elf3✓eVlf3 & [%LASTelf3 %eVlf3EV] & node2'↪γp)".
  rewrite last_lookup' -omo_write_op_length in LASTelf3.
  rewrite Eqgenl3 in LASTelf3. inversion LASTelf3. subst elf3. clear LASTelf3.
  iDestruct (OmoEinfo_agree with "el3✓eVl3 elf3✓eVlf3") as %<-. iClear "elf3✓eVlf3".
  rewrite eVl3EV in eVlf3EV. inversion eVlf3EV. subst oloclf3 tvallf3. clear eVlf3EV. simpl.
  iDestruct (ghost_map_lookup with "Hγp3 node2'↪γp") as %node2'LPN3.
  apply lookup_gset_to_gmap_Some in node2'LPN3 as [node2'LP3%VALLP3 _].
  apply elem_of_list_lookup in node2'LP3 as [idxn2' Hidxn2'].

  (* Prove that `node2'` is not the last node in the latest path *)
  iDestruct "HLnode3" as "#HLnode3".
  iAssert (⌜ is_Some (LP3 !! (idxn2' + 1)%nat) ⌝)%I with "[]" as %[node3 Hnode3].
  { iDestruct "HLnode3" as (??) "[HMLnode₁ %LASTLP3]".
    rewrite lookup_lt_is_Some. destruct (le_lt_dec (length LP3) (idxn2' + 1)%nat) as [LE|LT]; [|done].
    have EQlen : length LP3 = idxn2' + 1 by apply lookup_lt_Some in Hidxn2'; lia.
    rewrite last_lookup EQlen (_: Init.Nat.pred (idxn2' + 1) = idxn2') in LASTLP3; [|lia].
    rewrite Hidxn2' in LASTLP3. inversion LASTLP3. subst Lnode.
    iDestruct (meta_agree with "HMnode2₁' HMLnode₁") as %[[-> ->]%pair_inj _]%pair_inj. lia. }

  (* Access the invariant for `node2'` on the latest path *)
  iDestruct (big_sepL_lookup_acc with "HLP3") as "[H HLP3]"; [exact Hidxn2'|].
  iDestruct ("H" $! node3 with "[]") as "H"; [done|].
  iDestruct "H" as (γl2'' γl3 γw2' genkl2 ? keyv3 ? dval3 ? Vk3 esl2 links2' ?) "(%&%&%& #Tγl2'' & #Tγl3 & #elf✓eVlf &
    %eVlfEV & _ & #HMl2 & Hγw2 & %LASTelf & PBγl3 & %LASTlinks2' & #HMl2₁ & #HMl3₁ & %LTkeyvkeyv3 & ILCEel3)".
  iDestruct (NodeTracked'_agree_2 with "Tnode2' Tγl2''") as %<-. iClear "Tγl2''".
  iDestruct (meta_agree with "HMnode2' HMl2") as %[<- <-]%pair_inj. iClear "HMl2".
  iDestruct (meta_agree with "HMnode2₁' HMl2₁") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMl2₁".
  iDestruct (mono_list_auth_own_agree with "Hγw2 Hγw3") as %[_ ->].
  rewrite last_lookup' -omo_write_op_length in LASTelf.
  rewrite Eqgenl3 in LASTelf. inversion LASTelf. subst elf. clear LASTelf.
  iDestruct (OmoEinfo_agree with "el3✓eVl3 elf✓eVlf") as %<-. iClear "elf✓eVlf".
  rewrite eVl3EV in eVlfEV. inversion eVlfEV. subst node3 tval Vm. clear eVlfEV.

  (* Access the per-key invariant for `keyv` *)
  have keyvkN3 : keyv ∈ dom kN3 by apply VALdom3.
  rewrite elem_of_dom in keyvkN3. destruct keyvkN3 as [x kN3keyv].
  iDestruct (big_sepM_delete with "HkN3") as "[H HkN3]"; [exact kN3keyv|].
  iDestruct "H" as (???? Ek3 omok3 ES3 GL3) "(-> & #keyv↪γ' & Mkeyv● & OEI3 & %COND_ES3 &
    GL3● & CESB3 & #OEC3)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".

  rewrite (_: Zseq keyv (keyv3 - 1) = keyv :: Zseq (keyv + 1) (keyv3 - 1)); last first.
  { rewrite (Zseq_split keyv keyv (keyv3 - 1)); try lia.
    rewrite {1}/Zseq (_: Z.to_nat (keyv - keyv + 1) = 1); [|lia]. done. }
  simpl. iDestruct "ILCEel3" as "[H ILCEel3]".
  iDestruct "H" as (GL3' bkeyv3 Vkeyv3) "[ILCEkeyv (%LASTGL3 & %LeVkeyv3Vl3 & %Hgenk2')]".
  rewrite decide_True in Hgenk2'; [|done]. destruct Hgenk2' as [-> LEGL3].
  iDestruct "ILCEkeyv" as (???? γgl3 stl3 links3) "(#keyv↪γ' & GL3●' & %LASTGL3' & Hγgl3 & %LASTlink3)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".
  iDestruct (mono_list_auth_own_agree with "GL3● GL3●'") as %[_ <-].
  iCombine "GL3● GL3●'" as "GL3●". iCombine "Hγw3 Hγw2" as "Hγw2".

  iDestruct (mono_list_auth_lb_valid with "GL3● GL2◯") as %[_ LEGL2GL3].
  eapply (prefix_lookup_Some _ GL3) in GL2genk2 as GL3genk2; [|done].
  rewrite last_lookup' GL3genk2 in LASTGL3'.
  inversion LASTGL3'. subst γgl3 stl3. clear LASTGL3'.

  iAssert (⌜ bkeyv3 = Some dnode2' ∧ Vkeyv3 = Vstk2 ⌝)%I with "[-]" as %[-> ->].
  { iPureIntro. rewrite last_lookup' fmap_length list_lookup_fmap GL3genk2 in LASTGL3.
    inversion LASTGL3. done. }

  iDestruct (big_sepL_lookup_acc with "CESB3") as "[H CESB3]"; [exact GL3genk2|].
  iDestruct "H" as (??? GL3') "([%EQ %LEGL3'] & #GL3'◯ & Hγgl3' & #SBlinks3 & #BIGlinks3)".
  inversion EQ. subst γgl st. clear EQ.
  iDestruct (mono_list_auth_own_agree with "Hγgl3 Hγgl3'") as %[_ <-].
  iDestruct (mono_list_auth_lb_valid with "GL3● GL3'◯") as %[_ LEGL3'GL3].

  (* Take the other half ownership of per-key `OmoAuth` from AU *)
  iMod "AU" as (?) "[H [_ Commit]]".
  iDestruct "H" as (????????????) "(Hγg' & keyv↪γ' & Mkeyv●')".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn0 γr0 γp0 γgn0 lb0 ub0. clear EQgname. iClear "Hγg'".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".
  iDestruct (OmoAuth_agree with "Mkeyv● Mkeyv●'") as %(_ & <- & <- & <-).
  iCombine "Mkeyv● Mkeyv●'" as "Mkeyv●".
  iDestruct (OmoAuth_Linearizable with "Mkeyv●") as %OMO_GOOD3.
  apply omo_stlist_length in OMO_GOOD3 as EQlenST3. rewrite fmap_length in EQlenST3.

  (* Insert a new `Delete` event *)
  set opId := length Ek3.
  set M' := {[opId]} ∪ M.
  set eVop := mkOmoEvent (Delete dnode2') V3 M'.

  iDestruct (view_at_mono_2 _ V3 with "⊒M@V2") as "⊒M@V3"; [solve_lat|].
  iMod (OmoAuth_insert_last_no_Token with "Mkeyv● ⊒M@V3 []")
    as "(Mkeyv● & #⊒M'@V3 & #opId✓eVop & _ & WCOMMIT)".
  { have ? : step opId eVop (Some dnode2', Vstk2) (None, V3).
    { apply per_key_step_Delete; try done. solve_lat. }
    iPureIntro. split_and!; try done. }
  iDestruct (OmoHbToken_finish with "Mkeyv●") as "[Mkeyv● Mkeyv●']".

  (* Update ghost resources *)
  set Ek3' := Ek3 ++ [eVop].
  set omok3' := omo_append_w omok3 opId [].
  set stlistk3' := GL3.*2 ++ [(None, V3)].
  set li3 := Link (li2.(node)) (length El3).

  iMod (mono_list_own_alloc [li3]) as (γkg3) "[[Hγkg3 Hγkg3'] #Hγkg3◯]".
  set GL3'' := GL3 ++ [(γkg3, (None, V3))].
  iDestruct (mono_list_lb_own_get with "GL3●") as "#GL3◯".
  iMod (mono_list_auth_own_update GL3'' with "GL3●") as "[[GL3● GL3●'] #GL3''◯]"; [by apply prefix_app_r|].
  iMod (mono_list_auth_own_update (omo_write_op omol3') with "Hγw2") as "[[Hγw2 Hγw2'] #Hγw2◯]".
  { rewrite Homol3 omo_append_w_write_op. by apply prefix_app_r. }

  (* Update resources for reachability analysis *)
  iDestruct (OmoLt_get_append_w _ _ _ _ _ _ (length El3) with "[Ml3●] el3✓eVl3") as "#el3<eln3".
  { rewrite -lookup_omo_wr_event in Eqgenl3. eapply lookup_omo_event_valid in Eqgenl3; [|done].
    unfold not. intros. subst el3. rewrite lookup_lt_is_Some in Eqgenl3. lia. }
  { rewrite Homol3. iFrame. }
  iPoseProof "Tnode2'" as "[Tnode2'inner _]".
  iDestruct (ShadowedBy_overwrite with "Tnode2'inner el3<eln3") as "#el3←eln3".
  iPoseProof "Tγl3" as "[Tγl3inner _]".
  iMod (new_link_to_existing_node with "PBγl3 [] el3←eln3 eln3✓eVln3 [] Tγl3inner") as "[PBγl3 #li3↦ₗγl3]";
    [done|by rewrite eVln3EV|].

  iMod (key_op_observed_link _ _ _ _ _ _ li3 with "OEI3 opId✓eVop []") as "[OEI3 #OE_opId_li3]".
  { unfold not. intros H. apply COND_ES3 in H. rewrite lookup_lt_is_Some in H. lia. }
  { iFrame "⊒Ili2@V2". iExists {[li3.(eid)]}. iSplitL.
    - iApply (OmoEview_mono_obj with "⊒iMli2''@V3"); set_solver-.
    - iApply view_at_objective_iff. iApply big_sepS_singleton.
      iExists li3.(eid). iSplitL; [|iPureIntro; set_solver-].
      iApply (OmoEq_get_from_Einfo with "eln3✓eVln3"). }

  (* Do an actual commit *)
  iMod ("Commit" $! dnode2' with "[$⊒V3 Mkeyv●' WCOMMIT]") as "HΦ".
  { iSplitL "Mkeyv●'"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
    - repeat iExists _. iFrame "Hγg HInv Tγh Iγh HMl₁ keyv↪γ ⊒Mh0 ⊒Vkl".
      iDestruct (view_at_elim with "⊒V3 ⊒M'@V3") as "$". done.
    - iPureIntro. split; [|by left]. clear -LeV0Vl1V1 LeV1V2 LeV2V2' LeV2'V3. solve_lat. }

  (* Close the invariant *)
  iDestruct ("CESB3" with "[Hγgl3']") as "CESB3".
  { repeat iExists _. iFrame "GL3'◯ Hγgl3' SBlinks3 BIGlinks3". done. }

  iAssert (|==> PerKeyOmoInv γkn γr (delete keyv kN3) ∗ ⎡ghost_map_auth γkn 1 kN3⎤ ∗
    [∗ list] keyv'' ∈ Zseq (keyv + 1) (keyv3 - 1),
      ∃ GL odk Vk, IsLastCE γkn γr li2.(node) (length El3) keyv'' GL ∗
        ⌜ last GL.*2 = Some (odk, Vk) ∧ Vk ⊑ V3 ∧ odk = None ⌝)%I
        with "[HkN3 ILCEel3 Hγkn3]" as ">(HkN3 & Hγkn3 & ILCEeln3)".
  { set x := length (Zseq (keyv + 1) (keyv3 - 1)).
    rewrite (_: Zseq (keyv + 1) (keyv3 - 1) = take x (Zseq (keyv + 1) (keyv3 - 1))); last first.
    { rewrite take_ge; [done|lia]. }
    move: x => x. iInduction x as [|x] "IHx".
    - rewrite take_0. iModIntro. iFrame "HkN3 Hγkn3". done.
    - destruct (le_lt_dec (length (Zseq (keyv + 1) (keyv3 - 1))) x) as [LE|LT].
      { iClear "BIGlinks3". do 2 (rewrite take_ge; [|lia]).
        iMod ("IHx" with "HkN3 ILCEel3 Hγkn3") as "H". iModIntro. iFrame "H". }

      have [k Hk] : is_Some (Zseq (keyv + 1) (keyv3 - 1) !! x) by rewrite lookup_lt_is_Some.
      rewrite (take_S_r _ _ k); [|done]. rewrite !big_sepL_snoc.
      iDestruct "ILCEel3" as "[ILCEel3 H]".
      iDestruct "H" as (GL bk Vk) "[ILCEk (%LASTGL & %LeVkVl3 & %LASTGLst)]".
      have NEQk : k ≠ keyv by apply lookup_Zseq_Some in Hk as [? _]; lia.
      rewrite decide_False in LASTGLst; [|done]. subst bk.

      iAssert (⌜ k ∈ dom kN3 ⌝)%I with "[-]" as %INCLk.
      { iDestruct "ILCEk" as (???????) "(#k↪γ & GL● & %LASTGL' & Hγgl & %LASTlinks)".
        iDestruct (ghost_map_lookup with "Hγkn3 k↪γ") as %kN3k.
        iPureIntro. rewrite elem_of_dom kN3k. done. }
      iMod (IsLastCE_update with "ILCEk HkN3 el3←eln3") as "[ILCEk HkN3]".
      { rewrite dom_delete_L. set_solver +INCLk NEQk. }

      iMod ("IHx" with "HkN3 ILCEel3 Hγkn3") as "(HkN3 & Hγkn3 & ILCEeln3)".
      iModIntro. iFrame "HkN3 Hγkn3 ILCEeln3". iExists GL,None,Vk. iFrame "ILCEk".
      iPureIntro. split_and!; try done. solve_lat. }

  iAssert ([∗ list] keyv'' ∈ Zseq (keyv + 1) (keyv3 - 1),
    ∃ gen V, IsCE γkn li2.(node) (length El3) keyv'' gen (None, V) ∗ ⌜ V ⊑ V3 ⌝)%I
    with "[-]" as "#ICEeln3".
  { iApply (big_sepL_impl with "ILCEeln3"). iModIntro. iIntros (idx k Hk) "H".
    iDestruct "H" as (GL bk Vk) "[H (%LASTGL & %LeVkV3 & ->)]".
    iDestruct (IsLastCE_IsCE with "H") as "H"; [done|].
    repeat iExists _. iFrame "H". iPureIntro. done. }

  iDestruct ("HLP3" with "[ILCEeln3 GL3●' Hγkg3' Hγw2' PBγl3 node2'↪γp]") as "HLP3".
  { iIntros (??). rewrite Hnode3 in H. inversion H. subst node'. clear H.
    repeat iExists _. iFrame "Tnode2' Tγl3 eln3✓eVln3 HMnode2' HMnode2₁' HMl3₁ Hγw2' PBγl3".
    iSplitR; last iSplitL "node2'↪γp"; last iSplitR; last iSplitR;
      [by rewrite eVln3EV|iFrame "node2'↪γp"|by rewrite Homol3 omo_append_w_write_op last_snoc|by rewrite last_snoc|].
    rewrite (_: Zseq keyv (keyv3 - 1) = keyv :: Zseq (keyv + 1) (keyv3 - 1)); last first.
    { rewrite (Zseq_split keyv keyv (keyv3 - 1)); try lia.
      rewrite {1}/Zseq (_: Z.to_nat (keyv - keyv + 1) = 1); [|lia]. done. }

    iSplit; [done|]. iSplitR "ILCEeln3".
    - iExists GL3'',None,V3. iSplitL; last first.
      { iPureIntro. rewrite decide_True; [|done]. subst GL3''.
        rewrite !app_length fmap_app last_snoc /=. split_and!; try done; lia. }
      repeat iExists _. iFrame "keyv↪γ GL3●' Hγkg3'". iPureIntro. rewrite last_snoc. done.
    - iApply (big_sepL_impl with "ILCEeln3"). iModIntro.
      iIntros (idx k Hk) "H".
      iDestruct "H" as (GL bk Vk) "[H (%LASTGL & %LeVkV3 & ->)]".
      iExists GL,None,Vk. iFrame "H". iPureIntro.
      rewrite decide_False; [done|]. rewrite /Zseq list_lookup_fmap in Hk.
      destruct (seq 0 (Z.to_nat (keyv3 - 1 - (keyv + 1) + 1)) !! idx) eqn:Hidx; [|done]. (* FIXME: use lookup_Zseq_Some *)
      inversion Hk. lia. }

  iMod (mono_list_auth_own_into_pown with "Hγgl3") as "#Hγgl3".

  iAssert (PerKeyOmoInv γkn γr kN3)%I with "[HkN3 GL3● Hγkg3 Mkeyv● OEI3 CESB3]" as "HkN3".
  { rewrite -{2}(insert_delete kN3 keyv (γkeyv, γskeyv, γkeyvo, γkeyvg)); [|done].
    iApply big_sepM_insert; [by rewrite lookup_delete|]. iFrame "HkN3".
    repeat iExists _. iFrame "GL3● keyv↪γ OEI3".

    iDestruct (OmoSnapOmo_get with "Mkeyv●") as "#Mkeyv◯".
    iDestruct (OmoUB_singleton with "opId✓eVop") as "#UBopId".
    iDestruct (OmoUB_into_gen _ _ _ _ _ _ _ _ (wr_event (length omok3))
      with "Mkeyv● UBopId") as %UBopId.
    { rewrite lookup_omo_wr_event omo_append_w_write_op omo_write_op_length.
      rewrite lookup_app_1_eq. done. }

    rewrite fmap_app /=. iFrame "Mkeyv●". iSplitR; [iPureIntro; done|].
    iSplitR; last iSplitL.
    - iPureIntro. intros e. split.
      + intros eIN. rewrite elem_of_union elem_of_singleton in eIN.
        destruct eIN as [eIN | ->].
        * apply COND_ES3 in eIN. rewrite lookup_lt_is_Some in eIN.
          rewrite lookup_lt_is_Some app_length /=. lia.
        * rewrite lookup_lt_is_Some app_length /=. lia.
      + intros He. rewrite lookup_lt_is_Some app_length /= in He.
        destruct (decide (e = length Ek3)) as [->|NEQe].
        * set_solver-.
        * have He' : is_Some (Ek3 !! e) by rewrite lookup_lt_is_Some; lia.
          rewrite -COND_ES3 in He'. clear -He'. set_solver.
    - iApply big_sepL_snoc. iFrame "CESB3".
      repeat iExists _. iFrame "GL3◯ Hγkg3". iSplitL; [iPureIntro; done|]. iSplitL.
      + iIntros (i j li lj) "(%Hli & %Hlj & %LTij)".
        destruct i; [|done]. destruct j; [|done]. lia.
      + iApply big_sepL_singleton.
        rewrite (take_ge GL3 (length GL3)); [|done].
        iApply big_sepL_forall. iIntros (idx gst Hgst).
        destruct (decide (idx = length GL3 - 1)) as [->|NEQidx].
        * rewrite GL3genk2 in Hgst. inversion Hgst. subst gst. clear Hgst.
          iExists γkeyvgl, (Some dnode2', Vstk2), _. iFrame "Hγgl3". iSplit; [done|].
          iApply big_sepL_forall. iIntros (idx li Hli).
          destruct (decide (idx = length links3 - 1)) as [->|NEQ].
          -- rewrite last_lookup' in LASTlink3.
             rewrite LASTlink3 in Hli. inversion Hli. subst li. clear Hli. done.
          -- apply lookup_lt_Some in Hli as LTidx.
             iDestruct ("SBlinks3" $! idx (length links3 - 1)%nat with "[]") as "H".
             { iPureIntro. rewrite last_lookup' in LASTlink3. split_and!; try done. lia. }
             iApply (ShadowedBy_trans with "H"); done.
        * iDestruct (big_sepL_lookup with "BIGlinks3") as "BIG".
          { rewrite last_lookup in LASTlink3. exact LASTlink3. }
          iDestruct (big_sepL_lookup _ _ idx with "BIG") as "H".
          { apply lookup_lt_Some in Hgst as LTidx. rewrite lookup_take; [|lia].
            eapply prefix_lookup_inv; [exact Hgst| |done].
            rewrite lookup_lt_is_Some. lia. }
          iDestruct "H" as (???) "(H1 & H2 & H3)". repeat iExists _. iFrame "H1 H2".
          iApply (big_sepL_impl with "H3"). iModIntro. iIntros (???) "SB".
          iApply (ShadowedBy_trans with "SB"); done.
    - iIntros (e eidx Heidx). subst omok3'.
      rewrite lookup_omo_before_append_w in Heidx.
      destruct (decide (eidx = wr_event (length omok3))) as [->|NEQ].
      + rewrite lookup_omo_wr_event omo_append_w_write_op in Heidx.
        rewrite omo_write_op_length lookup_app_1_eq in Heidx.
        inversion Heidx. subst e.
        iExists γkg3,(None,V3),[li3],li3. iFrame "Hγkg3◯".

        iDestruct (mono_list_idx_own_get (length omok3) with "GL3''◯") as "IDX".
        { rewrite EQlenST3 lookup_app_1_eq. done. }
        iFrame "IDX OE_opId_li3". iPureIntro. rewrite elem_of_list_lookup. exists 0. done.
      + iApply "OEC3". iPureIntro. done. }

  iDestruct ("Hnodes3" with "[Ml3● omol3↦ Hγw2 RESl3]") as "Hnodes3".
  { repeat iExists _. iFrame "Ml3● omol3↦ RESl3 HMnode2' HMnode2₁' Hγw2 Tnode2'".
    rewrite Homol3 omo_append_w_write_op. iSplitR; [done|]. iSplitR.
    - rewrite decide_True; [|lia]. iApply big_sepL_snoc. iFrame "Linkl3".
      repeat iExists _. iFrame "eln3✓eVln3 li3↦ₗγl3 Tγl3 HMl3₁ ICEeln3".
      rewrite eVln3EV. iSplitR; last iSplitR. 2: iPureIntro; split; [done|]; by right.
      { iApply (OmoEview_mono_obj with "⊒iMli2''@V3"); set_solver-. }
      rewrite -omo_write_op_length {1}(_: length omol3 = S (length omol3 - 1)); [|lia]. iSplitR.
      { iDestruct (mono_list_idx_own_get (length omol3 - 1)%nat with "Hγw2◯") as "IDX".
        { rewrite lookup_app_l; [done|]. apply lookup_lt_Some in Eqgenl3. done. }
        repeat iExists _. iFrame "IDX el3✓eVl3". iPureIntro. rewrite eVl3EV. done. }

      iAssert (⌜ Vk3 ⊑ Vl3 ⌝)%I with "[-]" as "%LeVk3Vl3".
      { iDestruct (big_sepL_lookup with "Linkl3") as "H"; [exact Eqgenl3|].
        iDestruct "H" as (????????) "(EINFO & _ & [%EV _] & _ & HM & NT & _ & [%LE _] & _)".
        iDestruct (OmoEinfo_agree with "el3✓eVl3 EINFO") as %<-.
        rewrite eVl3EV in EV. inversion EV. subst node' tval Vm.
        iDestruct (meta_agree with "HMl3₁ HM") as %[<- <-]%pair_inj.
        iDestruct (NodeTracked'_agree_2 with "Tγl3 NT") as %<-.
        iPureIntro. done. }
      iSplit. { iPureIntro. split; [|done]. solve_lat. }
      rewrite decide_False; [|lia]. rewrite Nat.sub_add; [|lia].

      iExists V3. iSplitL; [|iPureIntro; done].
      repeat iExists _. iFrame "keyv↪γ Hγkg3◯".
      iDestruct (mono_list_idx_own_get (length GL3) with "GL3''◯") as "IDX"; [by rewrite lookup_app_1_eq|].
      iFrame "IDX". iPureIntro. rewrite elem_of_list_lookup. exists 0. done.
    - repeat iExists _. iFrame "eln3✓eVln3". rewrite last_snoc eVln3EV. iSplit; [done|].
      simpl. iIntros (?). subst node2'.
      iDestruct (meta_agree with "HMnode2₁' HMl₁") as %[[<- <-]%pair_inj <-]%pair_inj. lia. }

  iMod ("Hclose" with "[-HΦ]") as "_".
  { iModIntro. repeat iExists _. iFrame "Hγg". iFrame.
    iFrame "HLnode3 TNG3". iPureIntro. done. }

  (* Now, we perform physical deletion and return `true` *)
  iModIntro. wp_pures. rewrite shift_0. wp_bind (casʳᵉˡ(_,_,_))%E.

  (* Inv access 4 *)
  iInv "HInv" as ">H" "Hclose".
  iDestruct "H" as (γkn4 γr4 γp4 γgn4 lb4 ub4 kN4 nodes4 LP4 LPN4) "(%NG4 & Hγg' & Hγr4 &
    Hγkn4 & Hγp4 & Hγgn4 & HkN4 & Hnodes4 & HLP4 & HLnode4 & #TNG4 & (%VALdom4 & %VALLP4 &
    %SubLPN4NG4 & %LPl4 & %LTlb4ub4))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn4 γr4 γp4 γgn4 lb4 ub4. clear EQgname. iClear "Hγg'".

  (* Get non atomic points-to resource for the data field first *)
  iAssert (NodesInv γr γkn γp γgn nodes4 lb ub l ∗ ReachableInv γr nodes4 ∗ (∃ q, (node2' >> 2) ↦{q} #dnode2'))%I
    with "[Hnodes4 Hγr4]" as "(Hnodes4 & Hγr4 & node2'₂↦)".
  { iDestruct (ReachableInv_NodeTracked' with "Hγr4 Tnode2'") as %H.
    iDestruct (big_sepS_elem_of_acc with "Hnodes4") as "[H Hnodes4]"; [exact H|].
    iDestruct "H" as (???????????) "(H1 & H2 & HM & HM₁ & H3 & H4 & T & RES & H6)".
    iDestruct (NodeTracked'_agree_1 with "Tnode2' T") as %<-. iClear "T".
    iDestruct (meta_agree with "HMnode2' HM") as %[<- <-]%pair_inj. iClear "HM".
    iDestruct (meta_agree with "HMnode2₁' HM₁") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HM₁".
    iDestruct (NodeResource_dup with "RES") as "[RES RES']".
    iDestruct (view_at_mono_2 _ V2 with "RES'") as "(_ & _ & _ & pts)"; [solve_lat|].
    iDestruct (view_at_elim with "⊒V2 pts") as "pts".

    iDestruct ("Hnodes4" with "[H1 H2 H3 H4 H6 RES]") as "Hnodes4".
    { repeat iExists _. iFrame "H1 H2 H3 H4 H6 RES HMnode2' HMnode2₁' Tnode2'". }
    iFrame "Hnodes4 Hγr4 pts". }

  iDestruct "Hnode2" as (γl4) "[Tγl4 ⊒Ml4]".
  iDestruct (ReachableInv_NodeTracked' with "Hγr4 Tγl4") as %node2nodes4.
  iDestruct (big_sepS_delete with "Hnodes4") as "[H Hnodes4]"; [exact node2nodes4|].
  iDestruct "H" as (γl4' γls4 El4 omol4 mol4 keyv4 dval4 Vb4 Vk4 genk4 γw4)
    "(Ml4● & omol4↦ & #HMl4 & #HMl4₁ & %COND_dval4 & Hγw4 & #Tγl4' & RESl4 & Linkl4 & LastLinkl4)".
  iDestruct (NodeTracked'_agree_1 with "Tγl4 Tγl4'") as %<-. iClear "Tγl4'".
  iDestruct (OmoAuth_Linearizable with "Ml4●") as %OMO_GOODl4.
  iDestruct (OmoSnapOmo_get with "Ml4●") as "#Ml4◯".
  iDestruct (OmoAuth_omo_nonempty with "Ml4●") as %Nomol4.
  have NZomol4 : length omol4 ≠ 0 by destruct omol4.

  iDestruct "⊒Ml4" as (iMl4) "[⊒iMl4 COND_iMl4]".
  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅
    with "[$Ml4● $omol4↦ $⊒iMl4 $⊒V3]"); try done; [solve_ndisj|].
  iIntros (b4 el4 genl4 vl4 Vl4 V4 mol4' omol4' eVl4 eVln4)
    "(Pures & _ & #el4✓eVl4 & #eln4✓eVln4 & Ml4● & #⊒V4 & #⊒Ml4'@V4 & omol4↦ & CASE)".
  iDestruct "Pures" as %(Eqgenl4 & eVl4EV & LeV3V4).
  iDestruct "CASE" as "[(Pures & _) | [Pures Vw4]]".
  { (* CAS failed *)
    iDestruct "Pures" as %(-> & NEqvl4 & -> & Homol4 & eVln4EV & eVln4SYNC).
    iDestruct (big_sepS_delete_2 with "[Ml4● omol4↦ Hγw4 RESl4 Linkl4 LastLinkl4] Hnodes4") as "Hnodes4".
    { repeat iExists _. iFrame "Ml4● omol4↦ RESl4 HMl4 HMl4₁ Tγl4".
      rewrite Homol4 omo_insert_r_write_op. iFrame "Hγw4 Linkl4 LastLinkl4". done. }

    iMod ("Hclose" with "[-HΦ node2'₂↦]") as "_"; [by repeat iExists _; iFrame "∗#"|].
    iModIntro. wp_pures.
    iDestruct "node2'₂↦" as (?) "pts". rewrite -[Z.to_nat 2]/(2%nat). wp_read.
    by iApply "HΦ". }

  (* CAS success *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "Vw4" as (Vw4 (Eqmol4 & Homol4 & eVln4EV & eVln4SYNC & LeVl4Vw4 &
    NEqVl4Vw4 & NLeV4Vl4 & NEqV3V4 & LeV4Vw4)) "_".

  destruct (decide (keyv4 = ub)) as [->|NEQkeyv4ub].
  { rewrite decide_False; [|lia]. iDestruct "Linkl4" as (?) "[#EINFO [%Homol4wr %eVlEV]]".
    rewrite omo_write_op_length Homol4wr /= in Eqgenl4. inversion Eqgenl4. subst el4.
    iDestruct (OmoEinfo_agree with "el4✓eVl4 EINFO") as %<-.
    rewrite eVl4EV in eVlEV. inversion eVlEV. }
  rewrite decide_True; [|lia]. iDestruct "Linkl4" as "#Linkl4".

  (* Prove that `keyv4 < keyv < keyv3` holds *)
  iAssert (⌜ (keyv4 < keyv)%Z ⌝)%I with "[-]" as %LTkeyv4keyv.
  { iDestruct (big_sepL_lookup with "Linkl4") as "H"; [exact Eqgenl4|].
    iDestruct "H" as (????????) "(EINFO & _ & [%MSG _] & _ & HM & _ & _ & [_ %LT] & _)".
    iDestruct (OmoEinfo_agree with "el4✓eVl4 EINFO") as %<-.
    rewrite eVl4EV in MSG. inversion MSG. subst node' tval Vm. clear MSG.
    iDestruct (meta_agree with "HMnode2₁' HM") as %[[<- <-]%pair_inj <-]%pair_inj. done. }

  (* Prove that `node2` is in the latest path LP4 *)
  iDestruct "LastLinkl4" as (????) "(#elf✓eVlf & [%LASTelf %eVlfEV] & node2↪γp)".
  rewrite last_lookup -omo_write_op_length (_: Init.Nat.pred (length omol4) = length omol4 - 1) in LASTelf; [|lia].
  rewrite Eqgenl4 in LASTelf. inversion LASTelf. subst elf. clear LASTelf.
  iDestruct (OmoEinfo_agree with "el4✓eVl4 elf✓eVlf") as %<-.
  rewrite eVl4EV in eVlfEV. inversion eVlfEV. subst oloc tval. clear eVlfEV. simpl.
  iDestruct (ghost_map_lookup with "Hγp4 node2↪γp") as %node2LPN4.
  apply lookup_gset_to_gmap_Some in node2LPN4 as [node2LP4%VALLP4 _].
  apply elem_of_list_lookup in node2LP4 as [idxn2 LP4idxn2].

  (* Prove that `node2'` is the immediate successor of `node2` in LP4 *)
  iAssert (⌜ LP4 !! (S idxn2) = Some node2' ⌝)%I with "[-]" as %LP4Sidxn2.
  { destruct (le_lt_dec (length LP4) (S idxn2)) as [LE|LT].
    { apply lookup_lt_Some in LP4idxn2 as LTidxn2.
      rewrite (_: idxn2 = Init.Nat.pred (length LP4)) in LP4idxn2; [|lia].
      iDestruct "HLnode4" as (??) "[HM %LAST]".
      rewrite last_lookup LP4idxn2 in LAST. inversion LAST. subst Lnode.
      iDestruct (meta_agree with "HMl4₁ HM") as %[[-> ->]%pair_inj _]%pair_inj. lia. }
    rewrite -lookup_lt_is_Some in LT. destruct LT as [n Hn].
    iDestruct (big_sepL_lookup with "HLP4") as "H"; [exact LP4idxn2|].
    iDestruct ("H" $! n with "[]") as "H"; [rewrite (_: S idxn2 = idxn2 + 1) in Hn; [done|lia]|].
    iDestruct "H" as (????????????) "(%&%&%&%& #Tnode2 & #Tn & #EINFO & %EV & _ &
      #HMnode2 & Hγw4' & %LAST & _)".
    iDestruct (NodeTracked'_agree_2 with "Tγl4 Tnode2") as %<-.
    iDestruct (meta_agree with "HMl4 HMnode2") as %[<- <-]%pair_inj.
    iDestruct (mono_list_auth_own_agree with "Hγw4 Hγw4'") as %[_ <-].
    rewrite last_lookup' -omo_write_op_length in LAST.
    rewrite Eqgenl4 in LAST. inversion LAST. subst elf. clear LAST.
    iDestruct (OmoEinfo_agree with "el4✓eVl4 EINFO") as %<-.
    rewrite eVl4EV in EV. inversion EV. subst n tval. done. }

  (* Prove that `node2''` is the immediate successor of `node2'` in LP4 *)
  iDestruct (ReachableInv_NodeTracked' with "Hγr4 Tnode2'") as %node2'nodes4.
  iAssert (⌜ LP4 !! (S (S idxn2)) = Some node2'' ⌝)%I with "[-]" as %LP4SSidxn2.
  { destruct (le_lt_dec (length LP4) (S (S idxn2))) as [LE|LT].
    { apply lookup_lt_Some in LP4Sidxn2 as LTSidxn2.
      rewrite (_: S idxn2 = Init.Nat.pred (length LP4)) in LP4Sidxn2; [|lia].
      iDestruct "HLnode4" as (??) "[HM %LAST]".
      rewrite last_lookup LP4Sidxn2 in LAST. inversion LAST. subst Lnode.
      iDestruct (meta_agree with "HMnode2₁' HM") as %[[-> ->]%pair_inj _]%pair_inj. lia. }
    rewrite -lookup_lt_is_Some in LT. destruct LT as [n Hn].
    iDestruct (big_sepL_lookup with "HLP4") as "H"; [exact LP4Sidxn2|].
    iDestruct ("H" $! n with "[]") as "H"; [rewrite (_: S (S idxn2) = S idxn2 + 1) in Hn; [done|lia]|].
    iDestruct "H" as (????????????) "(%&%&%&%& #Tnode2'' & #Tn & #EINFO & %EV & _ &
      #HMnode2'' & Hγwk2' & %LAST & _)".
    iDestruct (NodeTracked'_agree_2 with "Tnode2' Tnode2''") as %<-. iClear "Tnode2''".
    iDestruct (meta_agree with "HMnode2' HMnode2''") as %[<- <-]%pair_inj. iClear "HMnode2''".

    destruct (decide (node2' = node2)) as [->|NEQnode2'node2].
    { iDestruct (meta_agree with "HMnode2₁' HMl4₁") as %[[<- <-]%pair_inj <-]%pair_inj. lia. }
    destruct (decide (li2.(node) = γl4)) as [<-|NEQli2].
    { by iDestruct (NodeTracked'_agree_1 with "Tnode2' Tγl4") as %<-. }
    iDestruct (big_sepS_elem_of _ _ li2.(node) with "Hnodes4") as "H"; [set_solver +node2'nodes4 NEQli2|].
    iDestruct "H" as (???????????) "(Ml● & _ & #HM & #HM₁ & _ & Hγwk2 & #Tnode2'' & _ & Link & _)".
    iDestruct (NodeTracked'_agree_1 with "Tnode2' Tnode2''") as %<-.
    iDestruct (meta_agree with "HMnode2' HM") as %[<- <-]%pair_inj. iClear "HM".
    iDestruct (meta_agree with "HMnode2₁' HM₁") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HM₁".
    iDestruct (mono_list_auth_own_agree with "Hγwk2 Hγwk2'") as %[_ <-].
    iDestruct (mono_list_auth_lb_valid with "Hγwk2 Hγw2◯") as %[_ LEwromol3'omol].
    have Heln3 : omo_write_op omol !! (length omol3) = Some (length El3).
    { eapply prefix_lookup_Some; [|exact LEwromol3'omol].
      by rewrite Homol3 omo_append_w_write_op omo_write_op_length lookup_app_1_eq. }

    (* Prove that `eid = length El3` is still the last write event happened in node2' *)
    iDestruct (logical_deletion_last_message with "Hγwk2 Link eln3✓eVln3") as %LASTomol.
    { rewrite elem_of_list_lookup. by eexists. } { rewrite eVln3EV. done. } { lia. }
    rewrite LAST in LASTomol. inversion LASTomol. subst elf.
    iDestruct (OmoEinfo_agree with "eln3✓eVln3 EINFO") as %<-.
    rewrite eVln3EV in EV. inversion EV. subst n tval. done. }

  (* Update an invariant for the latest path `LP4` *)
  iDestruct (OmoLt_get_append_w _ _ _ _ _ _ (length El4) with "[Ml4●] el4✓eVl4") as "#el4<eln4".
  { rewrite -lookup_omo_wr_event in Eqgenl4. eapply lookup_omo_event_valid in Eqgenl4; [|done].
    unfold not. intros. subst el4. rewrite lookup_lt_is_Some in Eqgenl4. lia. }
  { rewrite Homol4. iFrame. }
  iPoseProof "Tγl4" as "[Tγl4inner _]".
  iDestruct (ShadowedBy_overwrite with "Tγl4inner el4<eln4") as "#el4←eln4".
  iMod (physical_deletion_LP_update with "HkN4 HLP4 HLnode4 Hnodes4 Hγr4 Hγp4 Hγkn4 []
    HMl4 HMl4₁ Hγw4 Tγl4 Linkl4 el4←eln4 el4✓eVl4 eln4✓eVln4") as (LPN4' ????) "(HkS4 & HLP4' &
      #HLnode4' & Hnodes4 & Hγr4 & Hγp4 & Hγkn4 & Hγw4 & #Tγl3' & #eln4↦γl3 & #HMl3₁' &
      #ICEkeyv4 & #BIG_ICE & [%VALLP4' %SubLPN4'LPN4])".
  { done. } { done. } { exact LP4SSidxn2. } { lia. }
  { rewrite last_lookup' -omo_write_op_length. done. }
  { eexists. rewrite eVl4EV. done. } { rewrite eVln4EV. done. } { solve_lat. }
  { iApply big_sepL_forall. iIntros (idx n Hn).
    rewrite lookup_drop lookup_take_Some in Hn. destruct Hn as [Hn LTidx].
    have EQidx : idx = 0 by lia. subst idx. rewrite Nat.add_0_r LP4Sidxn2 in Hn. inversion Hn. subst n.
    repeat iExists _. iFrame "Tnode2' HMnode2' eln3✓eVln3 Hγw2◯". iPureIntro.
    rewrite eVln3EV Homol3 omo_append_w_write_op last_snoc.
    split_and!; try done. solve_lat. }
  iDestruct (meta_agree with "HMl3₁ HMl3₁'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMl3₁'".
  iDestruct (NodeTracked'_agree_2 with "Tγl3 Tγl3'") as %<-. iClear "Tγl3'".

  (* Close the invariant *)
  iDestruct (big_sepS_delete_2 with "[Ml4● omol4↦ RESl4 Hγw4 node2↪γp] Hnodes4") as "Hnodes4".
  { repeat iExists _. iFrame "Ml4● omol4↦ HMl4 HMl4₁ RESl4 Tγl4".
    iDestruct (mono_list_lb_own_get with "Hγw4") as "#Hγw4◯".
    rewrite Homol4 omo_append_w_write_op. iFrame "Hγw4". iSplitR; [done|]. iSplitR.
    - rewrite decide_True; [|lia]. iApply big_sepL_snoc. iFrame "Linkl4".
      repeat iExists _. iFrame "eln4✓eVln4 HMl3₁ Tγl3 eln4↦γl3 BIG_ICE".
      iSplit; last iSplit. 2: iPureIntro; rewrite eVln4EV; split; [done|]; by left.
      { iApply (view_at_mono with "⊒Ml4'@V4"); [solve_lat|]. iApply OmoEview_mono; set_solver-. }
      rewrite {1}(_: length (omo_write_op omol4) = S (length (omo_write_op omol4) - 1));
        [|by rewrite -omo_write_op_length; lia]. iSplit.
      { rewrite -omo_write_op_length.
        iDestruct (mono_list_idx_own_get (length omol4 - 1)%nat with "Hγw4◯") as "IDX".
        { rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in Eqgenl4. }
        repeat iExists _. iFrame "IDX el4✓eVl4". iPureIntro. rewrite eVl4EV. done. }

      iAssert (⌜ Vk3 ⊑ Vw4 ⌝)%I with "[-]" as "%LeVk3Vw4".
      { iDestruct (big_sepL_lookup with "Linkl3") as "H"; [exact Eqgenl3|].
        iDestruct "H" as (????????) "(EINFO & _ & [%EV _] & _ & HMl3₁' & Tnode2'' & _ & [%Le _] & _)".
        iDestruct (OmoEinfo_agree with "el3✓eVl3 EINFO") as %<-.
        rewrite eVl3EV in EV. inversion EV. subst node' tval Vm. clear EV.
        iDestruct (NodeTracked'_agree_2 with "Tγl3 Tnode2''") as %<-.
        iDestruct (meta_agree with "HMl3₁ HMl3₁'") as %[<- <-]%pair_inj.
        iPureIntro. solve_lat. }

      iSplit; [iPureIntro; split; try done; lia|].
      destruct (decide (keyv4 = lb)) as [->|NEQkeyv4]; [done|]. simpl.

      iDestruct (big_sepL_lookup with "Linkl4") as "H"; [exact Eqgenl4|].
      iDestruct "H" as (????????) "(EINFO & _ & [%EV _] & _ & _ & _ & _ & _ & CASE & _)".
      iDestruct (OmoEinfo_agree with "el4✓eVl4 EINFO") as %<-.
      rewrite eVl4EV in EV. inversion EV. subst node' tval Vm. clear EV.
      rewrite decide_False; [|lia]. iDestruct "CASE" as (?) "[ICE %LeVVl4]".
      iDestruct "ICEkeyv4" as (?) "ICEkeyv4".
      iDestruct (IsCE_agree with "ICEkeyv4 ICE") as %->.
      repeat iExists _. iFrame "ICEkeyv4". iPureIntro. solve_lat.
    - repeat iExists _. iFrame "eln4✓eVln4".
      rewrite last_snoc eVln4EV. iSplit; [done|]. iFrame "node2↪γp". }

  iMod ("Hclose" with "[-HΦ node2'₂↦]") as "_".
  { iNext. repeat iExists _. iFrame "Hγg". iFrame. iFrame "HLnode4' TNG4".
    iPureIntro. split_and!; try done; [set_solver +SubLPN4NG4 SubLPN4'LPN4|].
    rewrite lookup_app_l; last first.
    { rewrite take_length. apply lookup_lt_Some in LP4idxn2. lia. }
    rewrite lookup_take_Some. split; try done. lia. }

  iDestruct "node2'₂↦" as (?) "pts".
  iModIntro. wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_read.
  by iApply "HΦ".
Qed.

End Harris_delete.
