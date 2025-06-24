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

Section Harris_lookup.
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

Lemma harris_lookup_spec (hfind : val) :
  harris_find_spec_weak' hfind →
  harris_lookup_spec' (code_harris_operations.harris_lookup hfind) Key SeenKey.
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
    "(Ml1● & omol1↦ & #HMl & #HMl₁' & %CONd_dval1 & Hγw1 & #Tγl1 & RESl & #Linkl & LastLinkl)".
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

  (* Close the invariant *)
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

  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_let.
  wp_apply (wp_delete _ _ _ _ [ #node2; #node2'] with "[c0↦ c1↦ †c]"); [solve_ndisj|simpl;lia|..].
  { rewrite -[Z.to_nat 2]/(2%nat) /=. iSplitR "†c"; [|by iLeft].
    rewrite own_loc_na_vec_cons own_loc_na_vec_singleton. iFrame. }
  iIntros "_". wp_pures. destruct od2 as [dnode2'|].
  - (* Found the key. Commit successful lookup event *)
    iDestruct "Hb2" as (γw2 Vk2) "(#HMnode2' & #HMnode2₁' & %LeVk2V2 & #Tnode2' & #⊒Mli2 & #Tnode2Eview)".
    wp_pures. rewrite -[Z.to_nat 2]/(2%nat).

    (* Inv access 2 *)
    iInv "HInv" as ">H" "Hclose".
    iDestruct "H" as (γkn2 γr2 γp2 γgn2 lb2 ub2 kN2 nodes2 LP2 LPN2) "(%NG2 & Hγg' & Hγr2 &
      Hγkn2 & Hγp2 & Hγgn2 & HkN2 & Hnodes2 & HLP2 & HLnode2 & #TNG2 & (%VALdom2 & %VALLP2 &
      %SubLPN2NG2 & %LPl2 & %LTlb2ub2))".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn2 γr2 γp2 γgn2 lb2 ub2. clear EQgname. iClear "Hγg'".

    (* Get non atomic points-to resource for the data field first *)
    iAssert (NodesInv γr γkn γp γgn nodes2 lb ub l ∗ ReachableInv γr nodes2 ∗
      (∃ q, (node2' >> 2) ↦{q} #dnode2') ∗ ⌜ (0 < dnode2')%Z ⌝)%I
      with "[Hnodes2 Hγr2]" as "(Hnodes2 & Hγr2 & node2'₂↦ & %COND_dnode2')".
    { iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tnode2'") as %H.
      iDestruct (big_sepS_elem_of_acc with "Hnodes2") as "[H Hnodes2]"; [exact H|].
      iDestruct "H" as (???????????) "(H1 & H2 & HM & HM₁ & %COND_dval & H4 & T & RES & H6)".
      iDestruct (NodeTracked'_agree_1 with "Tnode2' T") as %<-. iClear "T".
      iDestruct (meta_agree with "HMnode2' HM") as %[<- <-]%pair_inj. iClear "HM".
      iDestruct (meta_agree with "HMnode2₁' HM₁") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HM₁".
      iDestruct (NodeResource_dup with "RES") as "[RES RES']".
      iDestruct (view_at_mono_2 _ V2 with "RES'") as "(_ & _ & _ & pts)"; [solve_lat|].
      iDestruct (view_at_elim with "⊒V2 pts") as "pts".

      iDestruct ("Hnodes2" with "[H1 H2 H4 H6 RES]") as "Hnodes2".
      { repeat iExists _. iFrame "H1 H2 H4 H6 RES HMnode2' HMnode2₁' Tnode2'". done. }
      iFrame "Hnodes2 Hγr2 pts". done. }
    iDestruct "node2'₂↦" as (?) "pts". wp_read.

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
    set eVop := mkOmoEvent (Lookup (Some dnode2')) V2 M'.

    iDestruct (OmoAuth_OmoSnapStates with "Mkeyv● STk2◯") as %[LEomok2 LEstlistk2].
    iMod (OmoAuth_insert_ro_gen_no_Token with "Mkeyv● ⊒M@V2 []")
      as "(Mkeyv● & #⊒M'@V2 & _ & #opId✓eVop & RCOMMIT)".
    { have ? : step opId eVop (Some dnode2', Vstk2) (Some dnode2', Vstk2).
      { apply per_key_step_Lookup; try done. }
      iPureIntro. split_and!; try done.
      - eapply prefix_lookup_Some; try done.
      - rewrite /OmoUBgen. intros.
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

    iMod ("Commit" $! (Some dnode2') with "[$⊒V2 Mkeyv●' RCOMMIT]") as "HΦ".
    { iSplitL "Mkeyv●'"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
      - repeat iExists _. iFrame "HMl₁ Tγh". iFrame "#".
        iDestruct (view_at_elim with "⊒V2 ⊒M'@V2") as "$". done.
      - iPureIntro. clear -LeV0Vl1V1 LeV1V2. solve_lat. }

    iMod ("Hclose" with "[-HΦ]") as "_".
    { repeat iExists _. iFrame "Hγg TNG2". iFrame. iPureIntro. done. }

    iModIntro. by iApply "HΦ".
  - (* Couldn't find the key. Commit failing lookup event *)
    wp_apply wp_fupd. wp_pures.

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

    iMod ("Commit" $! None with "[$⊒V2 Mkeyv●' RCOMMIT]") as "HΦ".
    { iSplitL "Mkeyv●'"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
      - repeat iExists _. iFrame "HMl₁ Tγh". iFrame "#".
        iDestruct (view_at_elim with "⊒V2 ⊒M'@V2") as "$". done.
      - iPureIntro. clear -LeV0Vl1V1 LeV1V2. solve_lat. }

    iMod ("Hclose" with "[-HΦ]") as "_".
    { repeat iExists _. iFrame "Hγg TNG2". iFrame. iPureIntro. done. }

    iModIntro. by iApply "HΦ".
Qed.

End Harris_lookup.
