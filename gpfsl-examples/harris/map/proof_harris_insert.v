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

Section Harris_insert.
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

Lemma harris_insert_spec (hfind : val) :
  harris_find_spec_strong' hfind →
  harris_insert_spec' (code_harris_operations.harris_insert hfind) Key SeenKey.
Proof.
  intros hfind_spec N DISJ l tid γg V0 M keyv dval COND_dval.
  iIntros "#⊒V0 #SeenKey" (Φ) "AU".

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

  (* Close the invariant *)
  iDestruct ("Hnodes1" with "[Ml1● omol1↦ Hγw1 RESl Linkl LastLinkl]") as "Hnodes1".
  { repeat iExists _. iFrame "Ml1● omol1↦ HMl HMl₁ Tγh RESl".
    rewrite omo_insert_r_write_op decide_True; [|lia]. iFrame "Linkl". iFrame. done. }

  iMod ("Hclose" with "[Hγr1 Hγkn1 Hγp1 HkN1 HLP1 Hnodes1 HLnode1 Hγgn1]") as "_".
  { repeat iExists _. iFrame "∗#%". iPureIntro. split_and!; try done. }

  iModIntro. wp_write.
  wp_apply (hfind_spec N with "⊒V1 [] Hγg [] Tγh el1✓eVl1 [$c0↦ $c1↦ $LInv]"); try done.
  { lia. } { lia. } { rewrite eVl1EV. done. } { repeat iExists _. iFrame "HMl₁". iFrame "∗#%". }
  iIntros (b2 V2 omok2 stlistk2 genk2 node2 node2' γkeyvgl).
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

  iIntros "_". destruct b2 as [dnode2'|].
  { (* Found `keyv`. Commit successful lookup event *)
    wp_apply wp_fupd. wp_pures.
    iDestruct "Hb2" as (γw2 Vk2) "(#HMnode2' & #HMnode2₁' & %LeVk2V2 & #Tnode2' & #⊒Mli2 & #Tnode2Eview)".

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
    set eVop := mkOmoEvent (Lookup (Some dnode2')) V2 M'.

    iDestruct (OmoAuth_OmoSnapStates with "Mkeyv● STk2◯") as %[LEomok2 LEstlistk2].

    iAssert (⌜ (0 < dnode2')%Z ⌝)%I with "[-]" as %COND_dnode2'.
    { iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tnode2'") as %H.
      iDestruct (big_sepS_elem_of with "Hnodes2") as "H"; [exact H|].
      iDestruct "H" as (???????????) "(H1 & H2 & HM & HM₁ & %COND & H4 & T & RES & H6)".
      iDestruct (NodeTracked'_agree_1 with "Tnode2' T") as %<-. iClear "T".
      iDestruct (meta_agree with "HMnode2' HM") as %[<- <-]%pair_inj. iClear "HM".
      iDestruct (meta_agree with "HMnode2₁' HM₁") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HM₁".
      iPureIntro. done. }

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

    iMod ("Commit" $! false with "[$⊒V2 Mkeyv●' RCOMMIT]") as "HΦ".
    { iSplitR "RCOMMIT"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
      - repeat iExists _. iFrame "HMl₁ Tγh". iFrame "#".
        iDestruct (view_at_elim with "⊒V2 ⊒M'@V2") as "$". done.
      - iPureIntro. split; [|by eexists]. clear -LeV0Vl1V1 LeV1V2. solve_lat. }

    iMod ("Hclose" with "[-HΦ]") as "_".
    { repeat iExists _. iFrame "Hγg TNG2". iFrame. iPureIntro. done. }

    iModIntro. by iApply "HΦ". }

  (* Couldn't find `keyv` from the list. Continue insertion *)
  iDestruct "Hb2" as (γln2 γln2' keyvl2 keyvr2 dvall2 dvalr2 Vkl2 Vkr2) "(#HMnode2₁ & #HMnode2'₁ & #Tnode2 & #⊒Mnode2 &
    #Tnode2' & #⊒Mnode2'@V2 & [[%LTkeyvl2keyv %LTkeyvkeyvr2] [%LeVkl2V2 %LeVkr2V2]])".

  iApply wp_hist_inv; [done|]. iIntros "#HistInv".
  wp_seq. wp_if. wp_apply wp_new; [done|lia|done|].

  iIntros (node2'') "([†node2''|%] & node2''↦ & HMnode2'' & HMnode2''₁ & _)"; [|lia].
  rewrite !own_loc_na_vec_cons. iDestruct "node2''↦" as "(node2''↦ & node2''₁↦ & node2''₂↦ & _)".
  rewrite shift_lblock_assoc /=.
  wp_pures. rewrite shift_0. wp_write. wp_pures.
  rewrite -[Z.to_nat 1]/(1%nat). wp_write. wp_pures.
  rewrite -[Z.to_nat 2]/(2%nat). wp_write. wp_bind (casʳᵃ(_,_,_))%E.

  iCombine "node2''↦ node2''₁↦ node2''₂↦" as "node2''↦".
  iDestruct (view_at_intro_incl with "node2''↦ ⊒V2") as (V2') "(#⊒V2' & %LeV2V2' & node2''↦@V2')".

  (* Inv access 2 *)
  iInv "HInv" as ">H" "Hclose".
  iDestruct "H" as (γkn2 γr2 γp2 γgn2 lb2 ub2 kN2 nodes2 LP2 LPN2) "(%NG2 & Hγg' & Hγr2 &
    Hγkn2 & Hγp2 & Hγgn2 & HkN2 & Hnodes2 & HLP2 & HLnode2 & #TNG2 & (%VALdom2 & %VALLP2 &
    %SubLPN2NG2 & %LPl2 & %LTlb2ub2))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn2 γr2 γp2 γgn2 lb2 ub2. clear EQgname. iClear "Hγg'".

  clear GL2genk2 UBgenk2 Hgenk2 genk2.
  iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tnode2") as %node2nodes2.
  iDestruct (big_sepS_delete with "Hnodes2") as "[H Hnodes2]"; [exact node2nodes2|].
  iDestruct "H" as (γl2 γls2 El2 omol2 mol2 keyv2 dval2 Vb2 Vk2 genk2 γw2)
    "(Ml2● & omol2↦ & #HMnode2 & #HMnode2₁' & %COND_dval2 & Hγw2 & #Tnode2a & RESl2 & Linkl2 & LastLinkl2)".
  iDestruct (NodeTracked'_agree_1 with "Tnode2 Tnode2a") as %<-. iClear "Tnode2a".
  iDestruct (meta_agree with "HMnode2₁ HMnode2₁'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMnode2₁'".
  iDestruct (OmoAuth_Linearizable with "Ml2●") as %OMO_GOODl2.
  iDestruct (OmoSnapOmo_get with "Ml2●") as "#Ml2◯".
  iDestruct (OmoAuth_omo_nonempty with "Ml2●") as %Nomol2.
  have NZomol3 : length omol2 ≠ 0 by destruct omol2.

  iDestruct "⊒Mnode2" as (iMnode2) "[⊒iMnode2 COND_iMnode2]".
  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅
    with "[$Ml2● $omol2↦ $⊒iMnode2 $⊒V2']"); try done; [solve_ndisj|].
  iIntros (b2 el2 genl2 vl2 Vl2 V2'' mol2' omol2' eVl2 eVln2)
    "(Pures & _ & #el2✓eVl2 & #eln2✓eVln2 & Ml2● & #⊒V2'' & #⊒Mnode2'@V2'' & omol2↦ & CASE)".
  iDestruct "Pures" as %(Eqgenl2 & eVl2EV & LeV2'V2'').
  iDestruct "CASE" as "[(Pures & _) | [Pures Vw2]]".
  { (* CAS failed. retry *)
    iDestruct "Pures" as %(-> & NEqvl2 & -> & Homol2 & eVln2EV & eVln2SYNC).
    iDestruct (big_sepS_delete_2 with "[Ml2● omol2↦ Hγw2 RESl2 Linkl2 LastLinkl2] Hnodes2") as "Hnodes2".
    { repeat iExists _. iFrame "Ml2● omol2↦ HMnode2 HMnode2₁ Tnode2 RESl2".
      rewrite Homol2 omo_insert_r_write_op. iFrame "Hγw2 Linkl2 LastLinkl2". done. }

    iMod ("Hclose" with "[-AU node2''↦@V2' †node2'']") as "_"; [by repeat iExists _; iFrame "∗#"|].
    iModIntro. wp_if.
    iDestruct (view_at_mono_2 _ V2'' with "node2''↦@V2'") as "node2''↦@V2''"; [solve_lat|].
    iDestruct (view_at_elim with "⊒V2'' node2''↦@V2''") as "(node2''↦ & node2''₁↦ & node2''₂↦)".
    wp_apply (wp_delete _ _ _ _ [ #node2'; #keyv; #dval] with "[node2''↦ node2''₁↦ node2''₂↦ †node2'']");
      [solve_ndisj|simpl;lia|..].
    { rewrite -[Z.to_nat 3]/(3%nat) /=. iSplitR "†node2''"; [|by iLeft].
      rewrite !own_loc_na_vec_cons own_loc_na_vec_nil shift_lblock_assoc /=. iFrame. }
    iIntros "_". wp_seq. iApply ("IH" with "AU"). }

  (* CAS success. Commit `Insert` event *)
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "Vw2" as (Vw2 (Eqmol2 & Homol2 & eVln2EV & eVln2SYNC & LeVl2V2'' &
    NEqVl2V2'' & NLeV2''Vl2 & NEqV2'V2'' & ->)) "_".
  rewrite decide_True; [|lia]. iDestruct "Linkl2" as "#Linkl2".

  (* Prove that `node2` is on the latest path from head *)
  iDestruct "LastLinkl2" as (????) "(#EINFO & [%LAST %EV] & node2↪γp)".
  rewrite last_lookup' -omo_write_op_length in LAST.
  rewrite Eqgenl2 in LAST. inversion LAST. subst elf. clear LAST.
  iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
  rewrite eVl2EV in EV. inversion EV. subst oloc tval. clear EV. simpl.
  iDestruct (ghost_map_lookup with "Hγp2 node2↪γp") as %node2LPN2.
  apply lookup_gset_to_gmap_Some in node2LPN2 as [node2LP2%VALLP2 _].
  apply elem_of_list_lookup in node2LP2 as [idxn2 Hidxn2].

  (* Prove that `node2'` is the immediate successor of `node2` on the latest path *)
  iDestruct "HLnode2" as "#HLnode2".
  iAssert (⌜ is_Some (LP2 !! (idxn2 + 1)%nat) ⌝)%I with "[]" as %[node3 Hnode3].
  { iDestruct "HLnode2" as (??) "[HMLnode₁ %LASTLP2]".
    rewrite lookup_lt_is_Some.
    destruct (le_lt_dec (length LP2) (idxn2 + 1)%nat) as [LE|LT]; [|done].
    have EQlen : length LP2 = idxn2 + 1 by apply lookup_lt_Some in Hidxn2; lia.
    rewrite last_lookup' EQlen Nat.add_sub in LASTLP2.
    rewrite Hidxn2 in LASTLP2. inversion LASTLP2. subst Lnode.
    iDestruct (meta_agree with "HMnode2₁ HMLnode₁") as %[[-> ->]%pair_inj _]%pair_inj. lia. }

  rewrite -{2}(take_drop idxn2 LP2) (drop_S LP2 node2); [|done].
  iDestruct (big_sepL_app with "HLP2") as "(HLP2l & HLP & HLP2r)".
  iDestruct ("HLP" $! node3 with "[]") as "H".
  { iPureIntro. rewrite lookup_app_r; [|lia].
    rewrite (_: length (take idxn2 LP2) + 0 + 1 - length (take idxn2 LP2) = 1); [|lia]. simpl.
    rewrite lookup_drop (_: S idxn2 + 0 = idxn2 + 1); [|lia]. done. }
  iDestruct "H" as (????????????) "(%&%&%&%& #Tnode2'' & #Tnode2'a & #EINFO & %EV & _ & #HMnode2' & Hγw2' &
    %LASTesl & PBnode2' & %LASTlinks & #HMnode2₁' & #HMnode3₁ & %LTkeyvl2keyvr2 & BIG_ILCE)".
  iDestruct (meta_agree with "HMnode2 HMnode2'") as %[<- <-]%pair_inj. iClear "HMnode2'".
  iDestruct (meta_agree with "HMnode2₁ HMnode2₁'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMnode2₁'".
  iDestruct (NodeTracked'_agree_2 with "Tnode2 Tnode2''") as %<-. iClear "Tnode2''".
  iDestruct (mono_list_auth_own_agree with "Hγw2 Hγw2'") as %[_ <-]. iCombine "Hγw2 Hγw2'" as "Hγw2".
  rewrite last_lookup' -omo_write_op_length in LASTesl.
  rewrite Eqgenl2 in LASTesl. inversion LASTesl. subst elf. clear LASTesl.
  iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
  rewrite eVl2EV in EV. inversion EV. subst node3 tval Vm. clear EV.
  iDestruct (meta_agree with "HMnode2'₁ HMnode3₁") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMnode3₁".
  iDestruct (NodeTracked'_agree_2 with "Tnode2' Tnode2'a") as %<-. iClear "Tnode2'a".

  (* Access the per-key invariant for `keyv` *)
  have keyvkN2 : keyv ∈ dom kN2 by apply VALdom2.
  rewrite elem_of_dom in keyvkN2. destruct keyvkN2 as [x kN2keyv].
  iDestruct (big_sepM_delete with "HkN2") as "[H HkN2]"; [exact kN2keyv|].
  iDestruct "H" as (???? Ek2' omok2' ES2' GL2') "(-> & #keyv↪γ' & Mkeyv● & OEI2 & %COND_ES2 &
    GL2● & CESB2 & #OEC2)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".

  (* Obtain the fact that latest abstract state for `keyv` is `None` *)
  rewrite (Zseq_split keyvl2 (keyv - 1) (keyvr2 - 1)); [|lia|lia].
  rewrite (_: (keyv - 1 + 1 = keyv)%Z); [|lia].
  iDestruct "BIG_ILCE" as "[BIG_ILCE1 BIG_ILCE2]".
  rewrite (_: Zseq keyv (keyvr2 - 1) = keyv :: Zseq (keyv + 1) (keyvr2 - 1)); last first.
  { rewrite (Zseq_split keyv keyv (keyvr2 - 1)); [|lia|lia].
    rewrite {1}/Zseq (_: Z.to_nat (keyv - keyv + 1) = 1); [|lia].
    rewrite /= (_: (0%nat + keyv)%Z = keyv); [|lia]. done. }
  iDestruct "BIG_ILCE2" as "[H BIG_ILCE2]". iDestruct "H" as (GL2'' bstk2' Vstk2')
    "[ILCE (%LASTGL2 & %LeVstk2'Vl2 & %LASTGL2st)]".
  iClear "links2◯". clear li2links2 links2.
  iDestruct "ILCE" as (?????? links2) "(#keyv↪γ' & GL2●' & %LASTGL2' & links2● & %LASTlinks2')".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".
  iDestruct (mono_list_auth_own_agree with "GL2● GL2●'") as %[_ <-].
  iCombine "GL2● GL2●'" as "GL2●".
  rewrite decide_False in LASTGL2st; [|lia]. subst bstk2'.
  rewrite fmap_last LASTGL2' in LASTGL2.
  inversion LASTGL2. subst st. clear LASTGL2.

  (* Obtain another half ownership of per-key OmoAuth from AU *)
  iMod "AU" as (?) "[H [_ Commit]]".
  iDestruct "H" as (????????????) "(Hγg' & keyv↪γ' & Mkeyv●')".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn0 γr0 γp0 γgn0 lb0 ub0. clear EQgname. iClear "Hγg'".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk γks γko γkg. clear EQ. iClear "keyv↪γ'".
  iDestruct (OmoAuth_agree with "Mkeyv● Mkeyv●'") as %(_ & <- & <- & <-).
  iCombine "Mkeyv● Mkeyv●'" as "Mkeyv●".
  iDestruct (OmoAuth_Linearizable with "Mkeyv●") as %OMO_GOOD2.
  apply omo_stlist_length in OMO_GOOD2 as EQlenST2. rewrite fmap_length in EQlenST2.

  (* Insert a new `Insert` event *)
  set opId := length Ek2'.
  set M' := {[opId]} ∪ M.
  set eVop := mkOmoEvent (Insert dval) V2'' M'.

  iDestruct (view_at_mono_2 _ V2'' with "⊒M@V2") as "⊒M@V2''"; [solve_lat|].
  iMod (OmoAuth_insert_last_no_Token with "Mkeyv● ⊒M@V2'' []")
    as "(Mkeyv● & #⊒M'@V2'' & #opId✓eVop & _ & WCOMMIT)".
  { have ? : step opId eVop (None, Vstk2') (Some dval, V2'').
    { apply per_key_step_Insert; try done; solve_lat. }
    iPureIntro. split_and!; try done. rewrite fmap_last LASTGL2'. done. }
  iDestruct (OmoHbToken_finish with "Mkeyv●") as "[Mkeyv● Mkeyv●']".

  (* Update ghost resources *)
  set Ek2'' := Ek2' ++ [eVop].
  set omok2'' := omo_append_w omok2' opId [].
  set stlistk2'' := GL2'.*2 ++ [(Some dval, V2'')].
  set li2' := Link γln2 (length El2).

  (* Make append_only_loc for new node *)
  iDestruct "node2''↦@V2'" as "[node2''↦@V2' node2''₁↦@V2']".
  destruct (decide (node2'' ∈ dom NG2)) as [INnode2''|NINnode2''].
  { rewrite elem_of_dom in INnode2''. destruct INnode2'' as [x Hx].
    iDestruct (big_sepM_lookup with "TNG2") as "Tx"; [exact Hx|].
    iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tx") as %INx.

    iAssert (|={_}=> ∃ Vb, @{Vb} (∃ v, node2'' ↦ v))%I with "[-node2''↦@V2']" as ">(%Vb & %v & ptr)".
    { destruct (decide (x = γln2)) as [->|NEQx].
      - iDestruct (NodeTracked'_agree_1 with "Tx Tnode2") as %->.
      iExists (Vb2 ⊔ V2''). iCombine "Ml2● HistInv" as "RES".
        iDestruct (view_at_objective_iff _ (Vb2 ⊔ V2'') with "RES") as "RES". iCombine "RES omol2↦" as "RES".
        rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].
        iIntros "[[Ml2● #HistInv] omol2↦]".
        iMod (append_only_loc_to_na with "HistInv Ml2● omol2↦") as (???) "[node2↦ _]"; [solve_ndisj|].
        iModIntro. iExists _. iFrame "node2↦".
      - iDestruct (big_sepS_elem_of _ _ x with "Hnodes2") as "H"; [set_solver +INx NEQx|].
        iDestruct "H" as (???????????) "(Ml● & omo↦ & _ & _ & _ & _ & T & _)".
        iDestruct (NodeTracked'_agree_1 with "Tx T") as %<-.
        iCombine "Ml● HistInv" as "RES".
        iDestruct (view_at_objective_iff _ Vb with "RES") as "RES". iCombine "RES omo↦" as "RES".
        iExists Vb. rewrite -view_at_fupd. iApply (view_at_mono with "RES"); [done|].
        iIntros "[[Ml● #HistInv] omol↦]".
        iMod (append_only_loc_to_na with "HistInv Ml● omol↦") as (???) "[node2''↦ _]"; [solve_ndisj|].
        iModIntro. iExists _. iFrame "node2''↦". }

    iDestruct (view_at_mono_2 _ (V2' ⊔ Vb) with "node2''↦@V2'") as "ptr1"; [solve_lat|].
    iDestruct (view_at_mono_2 _ (V2' ⊔ Vb) with "ptr") as "ptr2"; [solve_lat|].
    iCombine "ptr1 ptr2" as "ptr".
    rewrite own_loc_na_combine' own_loc_na_frac_1. iDestruct "ptr" as %frac. done. }

  iAssert (|==> @{V2''} (∃ γln2'' γls2'' V2''' (eVl0 : omo_event loc_event), ⌜ γln2'' ∉ nodes2 ⌝ ∗ ⊒V2''' ∗
    OmoAuth γln2'' γls2'' (1/2)%Qp [eVl0] (omo_append_w [] 0 []) [(0, (#node2', V2'''))] _ ∗ @{V2'''} OmoEview γln2'' {[0]} ∗
    append_only_loc node2'' γln2'' ∅ cas_only ∗ OmoEinfo γln2'' 0 eVl0 ∗ ⌜ eVl0.(type) = WriteE (#node2', V2''') ∧ V2'' ⊑ V2''' ⌝))%I
      with "[node2''↦@V2']" as ">(%γln2'' & %γls2'' & %V2''' & %eVl0 & %NINγln2'' & #⊒V2'''@V2'' & Ml2''● &
        #⊒Ml2''@V2'' & omol2''↦ & #el0✓eVl0 & [%eVl0EV %LeV2''V2'''])".
  { iAssert (@{V2''} ⊒V2'')%I with "[]" as "#⊒V2''@V2''"; [done|].
    iDestruct (view_at_mono_2 _ V2'' with "node2''↦@V2'") as "node2''↦@V2''"; [solve_lat|].
    iCombine "node2''↦@V2'' ⊒V2''@V2''" as "RES".
    rewrite -view_at_bupd. iApply (view_at_mono with "RES"); [done|]. iIntros "[node2''↦ #⊒V2'']".
    iMod (append_only_loc_cas_only_from_na_rel_cofinite nodes2 with "⊒V2'' node2''↦") as (γln2'' γls2'' V2''' eVl0)
      "(%NINγln2'' & #⊒V2''' & Ml2''● & [#⊒Ml2''@V2''' #⊒V2''@V2'''] & omol2''↦ & _ & #el0✓eVl0 & [%eVl0EV _])"; [done|].
    iModIntro. repeat iExists _. iSplit; [iPureIntro; exact NINγln2''|]. iFrame "⊒V2''' Ml2''● ⊒Ml2''@V2''' omol2''↦ el0✓eVl0".
    rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V2''@V2'''" as %?. done. }
  iAssert (⌜ V2''' = V2'' ⌝)%I with "[]" as %->.
  { iDestruct (view_at_unfold with "⊒V2'''@V2''") as "H". rewrite monPred_at_in. iDestruct "H" as %?. solve_lat. }
  iEval (rewrite view_at_objective_iff) in "Ml2''● el0✓eVl0 ⊒Ml2''@V2''".

  set li0 := Link γln2'' 0.

  iMod (mono_list_own_alloc [li0]) as (γkg2) "[[Hγkg2 Hγkg2'] #Hγkg2◯]".
  set GL2'' := GL2' ++ [(γkg2, (Some dval, V2''))].
  iDestruct (mono_list_lb_own_get with "GL2●") as "#GL2'◯".
  iMod (mono_list_auth_own_update GL2'' with "GL2●") as "[[GL2● GL2●'] #GL2''◯]"; [by apply prefix_app_r|].
  iMod (mono_list_auth_own_update (omo_write_op omol2') with "Hγw2") as "[[Hγw2 Hγw2'] #Hγw2◯]".
  { rewrite Homol2 omo_append_w_write_op. by apply prefix_app_r. }

  iMod (mono_list_own_alloc (omo_write_op (omo_append_w [] 0 []))) as (γwn2) "[[Hγwn2 Hγwn2'] #Hγwn2◯]".
  iMod (meta_set _ _ (length GL2', γwn2) nroot with "HMnode2''") as "#HMnode2''"; [solve_ndisj|].
  iMod (meta_set _ _ (keyv, dval, V2'') nroot with "HMnode2''₁") as "#HMnode2''₁"; [solve_ndisj|].

  (* Update resources for reachability analysis *)
  iDestruct (NodeResource_dup with "RESl2") as "[RESl2 RESl2']".
  iDestruct (view_at_mono_2 _ V2'' with "RESl2'") as "(#Iγln2@V2'' & #⊒γln2@V2'' & _)"; [solve_lat|].

  iDestruct (OmoLt_get_append_w _ _ _ _ _ _ (length El2) with "[Ml2●] el2✓eVl2") as "#el2<eln2".
  { rewrite -lookup_omo_wr_event in Eqgenl2. eapply lookup_omo_event_valid in Eqgenl2; [|done].
    unfold not. intros. subst el2. rewrite lookup_lt_is_Some in Eqgenl2. lia. }
  { rewrite Homol2. iFrame. }
  iPoseProof "Tnode2" as "[Tnode2inner _]".
  iDestruct (ShadowedBy_overwrite with "Tnode2inner el2<eln2") as "#el2←eln2".

  iMod (new_link_to_new_node' γln2'' with "Hγr2 eln2✓eVln2 [$Iγln2@V2'']")
    as "(Hγr2 & #Tnode2'' & #Iγln2''@V2'' & PBnode2'' & #li2↦ₗγln2'')"; [done|by rewrite eVln2EV|..].
  { iExists {[length El2]}. iSplitL.
    - iApply (OmoEview_mono_obj with "⊒Mnode2'@V2''"); set_solver-.
    - iApply view_at_objective_iff. iApply big_sepS_singleton.
      iExists (length El2). iSplitL; [|iPureIntro; set_solver-].
      iApply (OmoEq_get_from_Einfo with "eln2✓eVln2"). }

  iDestruct (ShadowedBy_insert _ _ _ (Link γln2'' 0) with "el2←eln2 PBnode2''") as "#el2←el0"; [done|].
  iPoseProof "Tnode2'" as "[Tnode2'inner _]".
  iMod (new_link_to_existing_node with "PBnode2' [] el2←el0 el0✓eVl0 [] Tnode2'inner")
    as "[PBnode2' #li0↦ₗγln2']"; [done|by rewrite eVl0EV|].

  iMod (key_op_observed_link _ _ _ _ _ _ li0 with "OEI2 opId✓eVop [$Iγln2''@V2'']")
    as "[OEI2 #OE_opId_li0]".
  { unfold not. intros H. apply COND_ES2 in H. rewrite lookup_lt_is_Some in H. lia. }
  { iExists {[0]}.  iFrame "⊒Ml2''@V2''".
    iApply view_at_objective_iff. iApply big_sepS_singleton.
    iExists 0. iSplitL; [|iPureIntro; set_solver-].
    iApply (OmoEq_get_from_Einfo with "el0✓eVl0"). }

  (* Do an actual commit *)
  iMod ("Commit" $! true with "[$⊒V2'' Mkeyv●' WCOMMIT]") as "HΦ".
  { iSplitL "Mkeyv●'"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
    - repeat iExists _. iFrame "Hγg HInv Tγh Iγh HMl₁ keyv↪γ ⊒Mh0 ⊒Vkl".
      iDestruct (view_at_elim with "⊒V2'' ⊒M'@V2''") as "$". done.
    - iPureIntro. split; [|done]. clear -LeV0Vl1V1 LeV1V2 LeV2V2' LeV2'V2''. solve_lat. }

  (* Close the invariant *)
  iDestruct (OmoSnapOmo_get with "Mkeyv●") as "#Mkeyv◯".
  iDestruct (OmoAuth_OmoEview_obj with "Mkeyv● ⊒M'@V2''") as %VALM'.
  iDestruct (OmoAuth_Linearizable with "Mkeyv●") as %OMO_GOODk2'.
  iDestruct (OmoUB_singleton with "opId✓eVop") as "UBopId".
  iDestruct (OmoUB_into_gen _ _ _ _ _ _ _ _ (wr_event (length omok2')) with "Mkeyv● UBopId") as %UBopId.
  { rewrite lookup_omo_wr_event omo_append_w_write_op omo_write_op_length lookup_app_1_eq. done. }

  iMod (mono_list_auth_own_into_pown with "links2●") as "#links2●".
  iAssert ([∗ list] x ∈ GL2', ∃ γgl' st' links',
    ⌜ x = (γgl', st') ⌝ ∗ ⎡mono_list_auth_pown γgl' links'⎤ ∗
    [∗ list] li' ∈ links', ShadowedBy γr li' (Link γln2 (length El2)))%I with "[-]" as "#BIGSB'".
  { iDestruct (big_sepL_lookup with "CESB2") as "H".
    { rewrite last_lookup' in LASTGL2'. exact LASTGL2'. }
    iDestruct "H" as (????) "([%EQ %LElen] & #GL◯ & links● & #SBlinks2 & #BIG)".
    inversion EQ. subst γgl0 st. clear EQ.
    iDestruct (mono_list_auth_own_pown_agree with "links● links2●") as %[_ ->].
    iDestruct (big_sepL_lookup with "BIG") as "#BIG'".
    { rewrite last_lookup in LASTlinks2'. exact LASTlinks2'. }
    iDestruct (mono_list_auth_lb_valid with "GL2● GL◯") as %[_ PRE].
    iApply big_sepL_forall. iIntros (idx x Hx).

    destruct (decide (idx = length GL2' - 1)) as [->|NEQidx].
    - rewrite last_lookup' in LASTGL2'.
      rewrite LASTGL2' in Hx. inversion Hx. subst x.
      repeat iExists _. iSplit; [done|]. iFrame "links2●".
      iApply big_sepL_forall. iIntros (idx' li' Hidx').
      destruct (decide (idx' = length links2 - 1)) as [->|NEQidx'].
      + rewrite last_lookup' in LASTlinks2'.
        rewrite LASTlinks2' in Hidx'. inversion Hidx'. subst li'. clear Hidx'. done.
      + apply lookup_lt_Some in Hidx' as LTidx'.
        iDestruct ("SBlinks2" $! idx' (length links2 - 1)%nat with "[]") as "H".
        { iPureIntro. rewrite last_lookup' in LASTlinks2'.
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

  iDestruct (PointedBy_PBSnap_get with "PBnode2''") as "#PBnode2''◯".
  iAssert (PerKeyOmoInv γkn γr kN2)%I with "[HkN2 GL2●' CESB2 OEI2 Hγkg2' Mkeyv●]" as "HkN2".
  { rewrite -{2}(insert_delete kN2 keyv (γkeyv, γskeyv, γkeyvo, γkeyvg)); [|done].
    iApply big_sepM_insert; [by rewrite lookup_delete|]. iFrame "HkN2".

    repeat iExists _. iFrame "GL2●' OEI2 keyv↪γ".
    rewrite fmap_app /=. iFrame "Mkeyv●". iSplitR; [iPureIntro; done|].
    iSplitR; last iSplitL.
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
    - iApply big_sepL_snoc. iFrame "CESB2".
      repeat iExists _. iFrame "GL2'◯ Hγkg2'". iSplit; [done|]. iSplitR.
      + iIntros (i j li lj) "(%Hli & %Hlj & %LTij)".
        destruct i; [|done]. destruct j; [|done]. lia.
      + iApply big_sepL_singleton. rewrite (take_ge GL2' (length GL2')); [|done].
        iApply (big_sepL_impl with "BIGSB'"). iModIntro. iIntros (???) "H".
        iDestruct "H" as (???) "(H1 & H2 & H3)". repeat iExists _. iFrame "H1 H2".
        iApply (big_sepL_impl with "H3"). iModIntro. iIntros (???) "H".
        iApply (ShadowedBy_insert with "H []"); [|iFrame "PBnode2''◯"]. done.
    - iIntros (e eidx Heidx). subst omok2''.
      rewrite lookup_omo_before_append_w in Heidx.
      destruct (decide (eidx = wr_event (length omok2'))) as [->|NEQ].
      + rewrite lookup_omo_wr_event omo_append_w_write_op in Heidx.
        rewrite omo_write_op_length lookup_app_1_eq in Heidx.
        inversion Heidx. subst e. clear Heidx.
        iExists γkg2,(Some dval,V2''),[li0],li0. iFrame "Hγkg2◯".

        iDestruct (mono_list_idx_own_get (length omok2') with "GL2''◯") as "IDX".
        { rewrite EQlenST2 lookup_app_1_eq. done. }
        iFrame "IDX OE_opId_li0". iPureIntro. rewrite elem_of_list_lookup. exists 0. done.
      + iApply "OEC2". iPureIntro. done. }

  (* FIXME: this style of induction is repeated throughout the proof *)
  iAssert (|==> PerKeyOmoInv γkn γr kN2 ∗ ⎡ghost_map_auth γkn 1 kN2⎤ ∗
    [∗ list] keyv' ∈ Zseq keyvl2 (keyv - 1),
      ∃ GL odk Vk, IsLastCE γkn γr γln2 (length El2) keyv' GL ∗
        ⌜ last GL.*2 = Some (odk, Vk) ∧ Vk ⊑ V2''
        ∧ if decide (keyv' = keyvl2) then genk2 = length GL - 1 ∧ 1 ≤ length GL
        else odk = None ⌝)%I
      with "[HkN2 Hγkn2 BIG_ILCE1]" as ">(HkN2 & Hγkn2 & BIG_ILCE1)".
  { set x := length (Zseq keyvl2 (keyv - 1)).
    rewrite (_: Zseq keyvl2 (keyv - 1) = take x (Zseq keyvl2 (keyv - 1)));
      [|rewrite take_ge; [done|lia]].
    move: x => x. iInduction x as [|x] "IHx".
    - rewrite take_0. iModIntro. iFrame "HkN2 Hγkn2". done.
    - destruct (le_lt_dec (length (Zseq keyvl2 (keyv - 1))) x) as [LE|LT].
      { rewrite (take_ge _ (S x)); [|lia]. rewrite (take_ge _ x); [|lia].
        iMod ("IHx" with "HkN2 Hγkn2 BIG_ILCE1") as "H". iModIntro. iFrame "H". }

      have [k Hk] : is_Some (Zseq keyvl2 (keyv - 1) !! x) by rewrite lookup_lt_is_Some.
      rewrite (take_S_r _ _ k); [|done].
      iDestruct (big_sepL_snoc with "BIG_ILCE1") as "[BIG_ILCE1 H]".
      iDestruct "H" as (GL odk Vk) "[ILCEk (%LASTGL & %LeVkVl2 & %LASTGLst)]".

      iAssert (⌜ k ∈ dom kN2 ⌝)%I with "[-]" as %kIN.
      { iDestruct "ILCEk" as (???????) "[#k↪γ _]".
        iDestruct (ghost_map_lookup with "Hγkn2 k↪γ") as %kIN.
        iPureIntro. rewrite elem_of_dom kIN. done. }

      iMod (IsLastCE_update with "ILCEk HkN2 el2←eln2") as "[ILCEk HkN2]"; [done|].
      iMod ("IHx" with "HkN2 Hγkn2 BIG_ILCE1") as "(HkN2 & Hγkn2 & BIG_ILCE1)".
      iModIntro. iFrame "HkN2 Hγkn2". iApply big_sepL_snoc. iFrame "BIG_ILCE1".
      iExists GL,odk,Vk. iFrame "ILCEk". iPureIntro.
      split_and!; try done. solve_lat. }

  iAssert (|==> PerKeyOmoInv γkn γr kN2 ∗ ⎡ghost_map_auth γkn 1 kN2⎤ ∗
    [∗ list] keyv' ∈ Zseq keyv (keyvr2 - 1),
      ∃ GL odk Vk, IsLastCE γkn γr γln2'' 0 keyv' GL ∗
        ⌜ last GL.*2 = Some (odk, Vk) ∧ Vk ⊑ V2''
        ∧ if decide (keyv' = keyv) then length GL2' = length GL - 1 ∧ 1 ≤ length GL
        else odk = None ⌝)%I
      with "[HkN2 Hγkn2 BIG_ILCE2 GL2● Hγkg2]" as ">(HkN2 & Hγkn2 & BIG_ILCE2)".
  { rewrite (_: Zseq keyv (keyvr2 - 1) = keyv :: Zseq (keyv + 1) (keyvr2 - 1)); [simpl|]; last first.
    { rewrite (Zseq_split keyv keyv (keyvr2 - 1)); try lia.
      rewrite {1}/Zseq (_: Z.to_nat (keyv - keyv + 1) = 1); [|lia]. done. }
    iAssert (∃ GL odk Vk, IsLastCE γkn γr γln2'' 0 keyv GL ∗
      ⌜ last GL.*2 = Some (odk, Vk) ∧ Vk ⊑ V2''
      ∧ if decide (keyv = keyv)
      then length GL2' = length GL - 1 ∧ 1 ≤ length GL
      else odk = None ⌝)%I
      with "[GL2● Hγkg2]" as "H"; [|iFrame "H"].
    { iExists GL2'',(Some dval),V2''. iSplit.
      - repeat iExists _. iFrame "keyv↪γ GL2● Hγkg2". simpl. iPureIntro. rewrite last_snoc. done.
      - iPureIntro. split_and!; try done.
        + rewrite fmap_app last_snoc. done.
        + rewrite decide_True; [|done]. rewrite app_length /=. split_and!; try done; lia. }

    set x := length (Zseq (keyv + 1) (keyvr2 - 1)).
    rewrite (_: Zseq (keyv + 1) (keyvr2 - 1) = take x (Zseq (keyv + 1) (keyvr2 - 1)));
      [|rewrite take_ge; [done|lia]].
    move: x => x. iInduction x as [|x] "IHx".
    - rewrite take_0. iModIntro. iFrame "HkN2 Hγkn2". done.
    - destruct (le_lt_dec (length (Zseq (keyv + 1) (keyvr2 - 1))) x) as [LE|LT].
      { rewrite (take_ge _ (S x)); [|lia]. rewrite (take_ge _ x); [|lia].
        iMod ("IHx" with "HkN2 Hγkn2 BIG_ILCE2") as "H". iModIntro. iFrame "H". }

      have [k Hk] : is_Some (Zseq (keyv + 1) (keyvr2 - 1) !! x) by rewrite lookup_lt_is_Some.
      rewrite (take_S_r _ _ k); [|done].
      iDestruct (big_sepL_snoc with "BIG_ILCE2") as "[BIG_ILCE2 H]".
      iDestruct "H" as (GL bk Vk) "[ILCEk (%LASTGL & %LeVkVl2 & %LASTGLst)]".

      iAssert (⌜ k ∈ dom kN2 ⌝)%I with "[-]" as %kIN.
      { iDestruct "ILCEk" as (???????) "[#k↪γ _]".
        iDestruct (ghost_map_lookup with "Hγkn2 k↪γ") as %kIN.
        iPureIntro. rewrite elem_of_dom kIN. done. }

      iMod (IsLastCE_update with "ILCEk HkN2 el2←el0") as "[ILCEk HkN2]"; [done|].
      iMod ("IHx" with "HkN2 Hγkn2 BIG_ILCE2") as "(HkN2 & Hγkn2 & BIG_ILCE2)".
      iModIntro. iFrame "HkN2 Hγkn2". iApply big_sepL_snoc. iFrame "BIG_ILCE2".
      iExists GL,bk,Vk. iFrame "ILCEk". iPureIntro. split_and!; try done; [solve_lat|].
      apply lookup_Zseq_Some in Hk as [? _]. rewrite decide_False; [|lia].
      rewrite decide_False in LASTGLst; [|lia]. done. }

  iAssert (∃ bk Vk, IsCE γkn γln2 (length El2) keyvl2 genk2 (bk, Vk) ∗ ⌜ Vk ⊑ V2'' ⌝)%I
    with "[-]" as "#ICEkeyvl2".
  { iDestruct (big_sepL_lookup _ _ 0 with "BIG_ILCE1") as (???) "[ILCE %HGL]".
    { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia]. done. }
    rewrite (_: ((0 + 0)%nat + keyvl2 = keyvl2)%Z); [|lia].
    rewrite decide_True in HGL; [|lia]. destruct HGL as (LASTGL & LeVkV2'' & -> & HGL).
    iDestruct (IsLastCE_IsCE with "ILCE") as "ICE"; [done|].

    repeat iExists _. iFrame "ICE". iPureIntro. done. }

  iAssert ([∗ list] keyv' ∈ Zseq (keyvl2 + 1) (keyv - 1),
    ∃ gen Vk, IsCE γkn γln2 (length El2) keyv' gen (None, Vk) ∗ ⌜ Vk ⊑ V2'' ⌝)%I
    with "[-]" as "#ICE1".
  { rewrite (Zseq_split keyvl2 keyvl2 (keyv - 1)); [|lia|lia].
    iDestruct (big_sepL_app with "BIG_ILCE1") as "[_ BIG_ILCE1]".
    iApply (big_sepL_impl with "BIG_ILCE1"). iModIntro. iIntros (idx k Hidx) "H".
    iDestruct "H" as (GL bk Vk) "[ILCE (%LASTGL & %LeVkV2'' & %LASTGLst)]".
    apply lookup_Zseq_Some in Hidx as [LEidx _].
    rewrite decide_False in LASTGLst; [|lia]. subst bk.
    iDestruct (IsLastCE_IsCE with "ILCE") as "ICE"; [done|].
    repeat iExists _. iFrame "ICE". iPureIntro. done. }

  iAssert (IsCE γkn γln2'' 0 keyv (length GL2') (Some dval, V2''))%I with "[-]" as "#ICEkeyv".
  { repeat iExists _. iFrame "keyv↪γ".
    iDestruct (mono_list_idx_own_get (length GL2') with "GL2''◯") as "IDX"; [by rewrite lookup_app_1_eq|].
    iFrame "IDX Hγkg2◯". iPureIntro. set_solver-. }

  (* FIXME: repetition with previous *)
  iAssert ([∗ list] keyv' ∈ Zseq (keyv + 1) (keyvr2 - 1),
    ∃ gen Vk, IsCE γkn γln2'' 0 keyv' gen (None, Vk) ∗ ⌜ Vk ⊑ V2''⌝)%I
    with "[-]" as "#ICE2".
  { rewrite (Zseq_split keyv keyv (keyvr2 - 1)); [|lia|lia].
    iDestruct (big_sepL_app with "BIG_ILCE2") as "[_ BIG_ILCE2]".
    iApply (big_sepL_impl with "BIG_ILCE2"). iModIntro. iIntros (idx k Hidx) "H".
    iDestruct "H" as (GL bk Vk) "[ILCE (%LASTGL & %LeVkV2'' & %LASTGLst)]".
    apply lookup_Zseq_Some in Hidx as [LEidx _].
    rewrite decide_False in LASTGLst; [|lia]. subst bk.
    iDestruct (IsLastCE_IsCE with "ILCE") as "ICE"; [done|].
    repeat iExists _. iFrame "ICE". iPureIntro. done. }

  iMod (ghost_map_insert node2'' 0 with "Hγp2") as "[Hγp2 node2''↪γp]".
  { rewrite lookup_gset_to_gmap_None. set_solver +NINnode2'' SubLPN2NG2. }
  iMod (ghost_map_insert_persist node2'' γln2'' with "Hγgn2") as "[Hγgn2 #node2''↪γln2'']".
  { by rewrite -not_elem_of_dom. }
  iAssert (NodeTracked' γr γgn γln2'' node2'')%I with "[]" as "Tnode2''a"; [iFrame "#"|].
  iClear "Tnode2''". iRename "Tnode2''a" into "Tnode2''".
  rewrite -gset_to_gmap_union_singleton.

  iAssert (NodesInv γr γkn γp γgn ({[γln2'']} ∪ nodes2) lb ub l)%I with "[Hnodes2 node2↪γp RESl2
    node2''₁↦@V2' Ml2● omol2↦ Ml2''● omol2''↦ Hγw2' Hγwn2' node2''↪γp]" as "Hnodes2".
  { iDestruct (big_sepS_delete_2 with "[Ml2● omol2↦ RESl2 Hγw2' node2↪γp] Hnodes2") as "Hnodes2".
    { repeat iExists _. iFrame "Ml2● omol2↦ HMnode2 HMnode2₁ Hγw2' Tnode2 RESl2".
      rewrite decide_True; [|lia]. iSplitR; [done|]. iSplitR.
      - rewrite Homol2 omo_append_w_write_op. iApply big_sepL_snoc. iFrame "Linkl2".
        repeat iExists _. iFrame "eln2✓eVln2 HMnode2''₁ Tnode2'' li2↦ₗγln2''".
        iSplit; last iSplit. 2: iPureIntro; rewrite eVln2EV; split; [done|]; by left.
        { iApply (OmoEview_mono_obj with "⊒Mnode2'@V2''"); set_solver-. }

        iFrame "ICE1". iSplitR.
        { rewrite -omo_write_op_length {1}(_: length omol2 = S (length omol2 - 1)); [|lia].
          iDestruct (mono_list_idx_own_get (length omol2 - 1)%nat with "Hγw2◯") as "IDX".
          { rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in Eqgenl2. }
          repeat iExists _. iFrame "IDX el2✓eVl2". iPureIntro. rewrite eVl2EV. done. }

        iSplit; [iPureIntro; split; [done|]; lia|].
        destruct (decide (keyvl2 = lb)) as [->|NEQkeyvl2lb]; [done|]. simpl.

        iDestruct "ICEkeyvl2" as (odk Vk) "[ICEkeyvl2 %Le]".
        iAssert (⌜ odk = Some dvall2 ⌝)%I with "[-]" as %->.
        { iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact Eqgenl2|].
          iDestruct "H" as (????????) "(EINFO & _ & [%EV _] & _ & _ & _ & _ & _ & CASE & _)".
          iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
          rewrite eVl2EV in EV. inversion EV. subst node' tval Vm. clear EV.
          iEval (rewrite decide_False; [|lia]) in "CASE".
          iDestruct "CASE" as (?) "[ICE _]".
          iDestruct (IsCE_agree with "ICEkeyvl2 ICE") as %EQ.
          inversion EQ. done. }

        repeat iExists _. iFrame "ICEkeyvl2". iPureIntro. done.
      - repeat iExists _. rewrite Homol2 omo_append_w_write_op last_snoc. iFrame "eln2✓eVln2".
        iSplitR; [rewrite eVln2EV; done|]. simpl. done. }

    iApply big_sepS_insert; [done|]. iFrame "Hnodes2".
    repeat iExists _. iFrame "Ml2''● omol2''↦ HMnode2'' HMnode2''₁ Tnode2'' Hγwn2'".
    iSplitR; [done|]. iSplitL "node2''₁↦@V2'".
    { iFrame "Iγln2''@V2''".
      iDestruct "node2''₁↦@V2'" as "[pts1 pts2]". iSplitR; last iSplitL "pts1".
      - iExists {[0]}. iFrame "⊒Ml2''@V2''".
        iApply view_at_objective_iff. iApply big_sepS_singleton.
        iExists 0. iSplitL; [|iPureIntro; set_solver-].
        iApply (OmoEq_get_from_Einfo with "el0✓eVl0").
      - iExists 1%Qp. iFrame "pts1".
      - iExists 1%Qp. iFrame "pts2". }

    rewrite decide_True; [|lia]. iSplitR.
    - iApply big_sepL_singleton. repeat iExists _. simpl.
      iFrame "HMnode2'₁ Tnode2' el0✓eVl0 li0↦ₗγln2' ICE2".
      iSplitR; last iSplitR. 2: iPureIntro; rewrite eVl0EV; split; [done|]; by left. { iFrame "⊒Ml2''@V2''". }
      iSplitR; [iPureIntro; done|]. iSplitR. { iPureIntro. split_and!; [solve_lat|lia]. }

      rewrite decide_False; [|lia]. repeat iExists _. iFrame "ICEkeyv". iPureIntro. done.
    - repeat iExists _. iFrame "el0✓eVl0". rewrite eVl0EV. iSplitR; [done|]. simpl. done. }

  iAssert (LatestPath γkn γr γp γgn (take (S idxn2) LP2 ++ node2'' :: drop (S idxn2) LP2))%I
    with "[HLP2l HLP2r PBnode2'' PBnode2' BIG_ILCE1 BIG_ILCE2 Hγw2 Hγwn2]" as "HLP2".
  { iApply big_sepL_app. simpl. iSplitR "HLP2r PBnode2' BIG_ILCE2 Hγwn2".
    - erewrite take_S_r; [|done]. iApply big_sepL_snoc. iSplitL "HLP2l".
      + iApply (big_sepL_impl with "HLP2l"). iModIntro. iIntros (idx n Hn) "H".
        iIntros (node' Hnode'). iApply ("H" $! node' with "[]"). iPureIntro.

        apply lookup_lt_Some in Hidxn2 as LTidxn2. apply lookup_lt_Some in Hn as LTidx.
        rewrite lookup_app_l in Hnode'; [|rewrite app_length /=; lia].
        destruct (decide (idx + 1 = length (take idxn2 LP2))) as [EQidx|NEQidx].
        * rewrite lookup_app_r; [|lia]. rewrite -EQidx (_: idx + 1 - (idx + 1) = 0); [|lia]. simpl.
          rewrite EQidx lookup_app_1_eq in Hnode'. done.
        * rewrite lookup_app_l; [|lia].
          rewrite lookup_app_1_ne in Hnode'; [|done]. done.
      + iIntros (node' Hnode'). rewrite lookup_app_r in Hnode'; [|by rewrite app_length /=; lia].
        rewrite app_length /= (_: length (take idxn2 LP2) + 1 - (length (take idxn2 LP2) + 1) = 0) in Hnode'; [|lia].
        inversion Hnode'. subst node'. clear Hnode'.

        repeat iExists _. iFrame "Tnode2 Tnode2'' eln2✓eVln2 HMnode2 Hγw2 PBnode2'' HMnode2₁ HMnode2''₁".
        iSplitR; [by rewrite eVln2EV|]. iFrame "BIG_ILCE1".
        iPureIntro. rewrite Homol2 omo_append_w_write_op last_snoc. split_and!; try done.
    - iSplitR "HLP2r".
      + iIntros (node' Hnode'). rewrite lookup_app_r in Hnode'; [|lia].
        rewrite (_: length (take (S idxn2) LP2) + 0 + 1 - length (take (S idxn2) LP2) = 1) in Hnode'; [|lia].
        rewrite /= lookup_drop (_: S idxn2 + 0 = idxn2 + 1) in Hnode'; [|lia].
        rewrite Hnode3 in Hnode'. inversion Hnode'. subst node'. clear Hnode'.

        repeat iExists _. iFrame "Tnode2'' Tnode2' el0✓eVl0 HMnode2'' Hγwn2 PBnode2' HMnode2''₁ HMnode2'₁".
        iSplitR; [by rewrite eVl0EV|]. iFrame "BIG_ILCE2". iPureIntro. rewrite last_snoc. done.
      + iApply (big_sepL_impl with "HLP2r"). iModIntro. iIntros (idx n Hn) "H".
        iIntros (node' Hnode'). iApply ("H" $! node' with "[]"). iPureIntro.
        rewrite lookup_app_r in Hnode'; [|lia]. rewrite lookup_app_r; [|lia].
        rewrite (_: length (take (S idxn2) LP2) + S idx + 1 - length (take (S idxn2) LP2) = S (S idx)) in Hnode'; [|lia].
        rewrite (_: length (take idxn2 LP2) + S idx + 1 - length (take idxn2 LP2) = S (S idx)); [|lia]. done. }

  iMod ("Hclose" with "[-HΦ]") as "_".
  { iNext. repeat iExists _. iFrame "Hγg". iFrame. iSplitL; last iSplitL.
    - iDestruct "HLnode2" as (??) "[H %LAST]".
      repeat iExists _. iFrame "H". iPureIntro.
      have [? LAST'] : is_Some (last (drop (S idxn2) LP2)).
      { rewrite last_is_Some. unfold not. intros.
        apply (f_equal length) in H. rewrite drop_length /= in H.
        apply lookup_lt_Some in Hnode3. lia. }
      rewrite -(take_drop (S idxn2) LP2) last_app LAST' in LAST. inversion LAST. subst.
      rewrite last_app last_cons LAST'. done.
    - iApply big_sepM_insert; [by rewrite -not_elem_of_dom|]. iFrame "Tnode2'' TNG2".
    - iPureIntro. split_and!; try done.
      + rewrite /LP_valid. intros. have [EQnode|INnode] : node = node2'' ∨ node ∈ LPN2 by set_solver +H.
        * subst node. set_solver-.
        * apply VALLP2 in INnode. rewrite -(take_drop (S idxn2) LP2) in INnode. set_solver +INnode.
      + rewrite dom_insert_L. set_solver +SubLPN2NG2.
      + apply lookup_lt_Some in Hidxn2 as LTidxn2.
        rewrite lookup_app_l; [|by rewrite take_length; lia].
        rewrite lookup_take_Some. split; [done|lia]. }

  iModIntro. wp_pures. by iApply "HΦ".
Qed.

End Harris_insert.
