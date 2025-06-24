From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.priority_queue Require Import code_priority_queue spec_priority_queue proof_queue_def_lemma.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc reachability.

Local Instance frame_exist_instantiate_disabled :
  FrameInstantiateExistDisabled := {}.

Section proof_queue_insert.
Context `{!noprolG Σ, !atomicG Σ, !queueG Σ}.

Local Notation iProp := (iProp Σ).
Local Notation vProp := (vProp Σ).

Implicit Types
  (γg γk γs γks γkn γr γl γls γkg γgl γp γw γa γgn γm γms γmw : gname) (lb ub keyv : Z) (l node : loc) (nodes : gset gname)
  (kS : gmap Z (gname * gname * (history queue_event) * omoT * list per_key_state)) (kM : gmap Z (gname * eView))
  (kN : gmap Z (gname * gname)) (LP : list loc) (LPN : gset loc)
  (E : history queue_event) (Ed : history unit) (El : history loc_event) (eVl : omo_event loc_event)
  (GL : list (gname * per_key_state)) (OL : list ((Z * (gname * gname * (history queue_event) * omoT * list per_key_state)) * (gname * gname)))
  (NG : gmap loc gname) (Glvl : list (gname * gname * gname)) (ML TL : nat).

Local Open Scope nat_scope.

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Lemma queue_insert_spec :
  queue_find_spec' →
  node_alloc_spec' →
  queue_insert_next_set_spec' →
  queue_delete_spec' →
  queue_insert_spec' code_priority_queue.queue_insert Key SeenKey MaxLevel.
Proof.
  intros queue_find_spec node_alloc_spec queue_insert_next_set_spec queue_delete_spec.

  intros N DISJ l tid γg V0 M keyv ML0 TL LETLML.
  iIntros "#⊒V0 #SeenKey #MaxLevel" (Φ) "AU".
  iDestruct "SeenKey" as (γkn γr γp γgn lb ub ML γkeyv γskeyv γh Vkl)
    "(Hγg & keyv↪γ & ⊒M & SInv & Tγh & Iγh & HMl & ⊒Mh0 & ⊒Vkl & %CONDkeyv)".

  iDestruct "MaxLevel" as (??????) "Hγg'".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".

  wp_lam. wp_pure _. wp_apply wp_new; [done|lia|done|].
  iIntros (PL) "([†PL|%] & PL↦ & _)"; [|lia].
  wp_let. wp_pure _. wp_apply wp_new; [done|lia|done|].
  iIntros (SL) "([†SL|%] & SL↦ & _)"; [|lia]. wp_let.

  (* Prepare loop invariant *)
  iAssert (∃ (pvl0 : list val), PL ↦∗ pvl0 ∗ ⌜ (length pvl0 = ML + 1)%nat ⌝)%I with "[PL↦]" as (pvl0) "[PL↦ %LENpvl0]".
  { iExists _. iFrame "PL↦". iPureIntro. rewrite repeat_length. lia. }
  iAssert (∃ (svl0 : list val), SL ↦∗ svl0 ∗ ⌜ (length svl0 = ML + 1)%nat ⌝)%I with "[SL↦]" as (svl0) "[SL↦ %LENsvl0]".
  { iExists _. iFrame "SL↦". iPureIntro. rewrite repeat_length. lia. }
  iLöb as "IH" forall (pvl0 svl0 LENpvl0 LENsvl0) "PL↦ SL↦".

  (* Call `queue_find` *)
  wp_lam. wp_apply (queue_find_spec N with "⊒V0 [] keyv↪γ Hγg [$PL↦ $SL↦]"); try done. 1,2: lia.
  { repeat iExists _. iFrame "keyv↪γ". iFrame "#". done. }

  iIntros (b1 V1 pvl1 svl1 gen1 lidx1 γkg1 γgl1 GL1 links1 p1 li1 Vk1) "H".
  iDestruct "H" as "(#⊒V1 & #SeenKey@V1 & PL↦ & SL↦ & #GNγkeyv & #GL1◯ & #links1◯ & #OPli1 & #li1∈ESet & #⊒li1p1@V1 &
    getUB1 & #BIGpvl1 & #BIGsvl1 & (%LENpvl1 & %LENsvl1 & %LeV0Vk1V1 & %HGL1gen1 & %li1links1))".

  iAssert (@{V1} OmoEview γkeyv M)%I with "[-]" as "#⊒M@V1".
  { iDestruct "SeenKey@V1" as (???????????) "(Hγg' & keyv↪γ' & ⊒M@V1 & _)".
    rewrite !view_at_objective_iff.
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname.
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iFrame "⊒M@V1". }

  destruct b1.
  { (* We found `keyv`. Now check the mark field *)
    wp_pures. rewrite shift_0.

    destruct svl1 as [|sv1 svl1]. { simpl in LENsvl1. lia. }
    rewrite own_loc_na_vec_cons. iDestruct "SL↦" as "[SL↦ SL₁↦]".
    wp_read.

    iDestruct "BIGsvl1" as "[H BIGsvl1]".
    iDestruct "H" as (sn1 keyv1 Glvl1 γl1 genk1 Vkn1) "((-> & _ & %Hγl1 & %LeVkn1V1 & <- & ->) &
      [%nxt1 HMsn1] & [%γsn1 Tsn1] & ⊒Msn1)".

    wp_pures. rewrite -[Z.to_nat 3]/(3%nat). wp_bind (!ᵃᶜ _)%E.

    (* Inv access *)
    iInv "SInv" as ">H" "Hclose".
    iDestruct "H" as (γkn2 γr2 γp2 γgn2 lb2 ub2 ML2 kN2) "(%nodes2 & %LP2 & %LPN2 & %NG2 & Hγg' & Hγr2 & Hγkn2 & Hγp2 & Hγgn2 &
      HkN2 & Hnodes2 & HLP2 & HLnode2 & #TNG2 & (%VALdom2 & %VALLP2 & %SubLPN2NG2 & %LPl2 & %LTlb2ub2))".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn2 γr2 γp2 γgn2 lb2 ub2 ML2. clear EQgname. iClear "Hγg'".

    iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tsn1") as %γsn1nodes2.
    iDestruct (big_sepS_delete with "Hnodes2") as "[H Hnodes2]"; [exact γsn1nodes2|].
    iDestruct "H" as (??????) "(T & HM & (%Hγlsn1 & %LeLENGlvl1 & %EQLENGlvl2 &
      %VALkeyv1 & %CONDkeyv1lb) & Res & NMI & BIGGlvl1)".
    iDestruct (NodeTracked'_agree_1 with "Tsn1 T") as %<-. iClear "T".
    iDestruct (meta_agree with "HMsn1 HM") as %EQmeta. inversion EQmeta.
    subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

    iDestruct (NodeResource_dup with "Res") as "[Res Res']".
    iDestruct (view_at_mono_2 _ V1 with "Res'") as "Res'"; [solve_lat|].
    iDestruct (view_at_elim with "⊒V1 Res'") as "(_ & (%γm1 & %γms1 & %γmw1 & #HMsn1₃ & #⊒Mm1₀) & _)".

    iAssert (∃ Mm1, OmoEview γm1 Mm1 ∗ HbIncluded γkeyv γm1 M Mm1 NonPersist ∗ PerKeyOmoInv γkn γr γgn kN2 lb)%I
      with "[HkN2]" as (?) "(#⊒Mm1 & M⊢Mm1 & HkN2)".
    { have keyvkN2 : keyv ∈ dom kN2 by apply VALdom2; lia.
      rewrite elem_of_dom in keyvkN2. destruct keyvkN2 as [x HkN2keyv].
      iDestruct (big_sepM_lookup_acc with "HkN2") as "[H HkN2]"; [exact HkN2keyv|].
      iDestruct "H" as (?? Ek2 omok2 γkeyvg GL2) "([-> %EQlenGL2] & #GNγkeyv' & keyv↪γ' &
        Mkeyv● & GL2● & HGL2 & HBlinks2)".
      iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
      iDestruct (OmoGname_agree with "GNγkeyv GNγkeyv'") as %->. iClear "GNγkeyv'".

      iDestruct (OmoEview_update with "Mkeyv● ⊒M ⊒Mm1₀") as (Mm1) "(Mkeyv● & #⊒Mm1 & M⊢Mm1 & _)".
      iDestruct ("HkN2" with "[Mkeyv● GL2● HGL2 HBlinks2]") as "HkN2".
      { repeat iExists _. iFrame "GNγkeyv keyv↪γ Mkeyv● GL2● HGL2 HBlinks2". done. }

      iExists _. iFrame "HkN2 ⊒Mm1 M⊢Mm1". }
    iMod (HbIncluded_into_persist with "M⊢Mm1") as "#M⊢Mm1".

    iDestruct "NMI" as (??? Em2 omom2 mom2 Vb2) "(#HMsn1₃' & Ml2● & omol2↦ & Hγmw2● &
      %CONDlenomom2 & #Homom2₀ & #Homom2₁)".
    iDestruct (meta_agree with "HMsn1₃ HMsn1₃'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMsn1₃'".
    iDestruct (mono_list_lb_own_get with "Hγmw2●") as "#Hγmw2◯".

    wp_apply (append_only_loc_acquire_read with "[$Ml2● $⊒Mm1 $omol2↦ $⊒V1]"); [solve_ndisj|].
    iIntros (el2 genl2 vl2 Vl2 V2 eVl2 eVln2)
      "(Pures & Ml2● & _ & #UBl2 & #el2✓eVl2 & _ & #el2=eln2 & #⊒V2 & #⊒Ml2@V2 & omol2↦)".
    iDestruct "Pures" as %(Eqgenl2 & eVl2EV & LeV1Vl2V2 & eVln2EV & eVln2SYNC).

    destruct (decide (genl2 = 0)) as [->|NEQgenl2]; last first.
    { (* Read mark = true. Remove this node and retry the operation. *)
      apply lookup_lt_Some in Eqgenl2 as LTgenl2.
      rewrite -omo_write_op_length in LTgenl2.
      have EQ : genl2 = 1 by lia. subst genl2.

      iAssert (⌜ vl2 = #true ⌝)%I with "[-]" as %->.
      { iEval (rewrite Eqgenl2) in "Homom2₁".
        iDestruct "Homom2₁" as (??) "(EINFO & %EV & _)".
        iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
        rewrite eVl2EV in EV. inversion EV. subst vl2 Vm. clear EV. done. }

      (* Close the invariant *)
      iAssert (NodeMarkInv γkn sn1 γsn1 keyv gen1 lb ub Vkn1)%I with "[Ml2● omol2↦ Hγmw2●]" as "NMI".
      { repeat iExists _. iFrame "HMsn1₃ Ml2● omol2↦". rewrite omo_insert_r_length omo_insert_r_write_op.
        iFrame "Hγmw2● Homom2₀ Homom2₁". iPureIntro. lia. }
      iDestruct (big_sepS_delete_2 with "[Res NMI BIGGlvl1] Hnodes2") as "Hnodes2".
      { repeat iExists _. iFrame "Tsn1 HMsn1 NMI BIGGlvl1 Res". done. }
      iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 Hγgn2 HkN2 HLP2 HLnode2 Hnodes2]") as "_".
      { repeat iExists _. iFrame "∗#%". done. }

      iModIntro. wp_if.
      iDestruct (view_at_elim with "⊒V1 SeenKey@V1") as "SeenKey".
      wp_apply (queue_delete_spec with "[$Hγg $SeenKey]"); [done|..].
      { iSplitR; [iExists _; iFrame "Tsn1"|]. iSplitR.
        { repeat iExists _. iFrame "HMsn1".
          iApply (monPred_in_mono with "⊒V1"). simpl. solve_lat. }

        repeat iExists _. iFrame "HMsn1₃ el2✓eVl2".
        iDestruct (mono_list_idx_own_get with "Hγmw2◯") as "$"; [done|].
        iApply (monPred_in_mono with "⊒V2"). simpl. rewrite eVl2EV. solve_lat. }
      iIntros (b2) "_". wp_seq. clear b2.

      iAssert (SL ↦∗ (#sn1 :: svl1))%I with "[SL↦ SL₁↦]" as "SL↦".
      { rewrite own_loc_na_vec_cons. iFrame. }
      iApply ("IH" with "[] [] AU †PL †SL PL↦ SL↦").
      - iPureIntro. done.
      - iPureIntro. done. }

    (* Read mark = false. We will commit `Lookup true` event *)
    iPoseProof "Homom2₀" as (?) "(EINFO & [%Hlookup %EV] & LTBOgen1)".
    rewrite Eqgenl2 in Hlookup. inversion Hlookup. subst el2. clear Hlookup.
    iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
    rewrite eVl2EV in EV. inversion EV. subst vl2 Vl2. clear EV.

    (* Close the invariant *)
    iAssert (NodeMarkInv γkn sn1 γsn1 keyv gen1 lb ub Vkn1)%I with "[Ml2● omol2↦ Hγmw2●]" as "NMI".
    { repeat iExists _. iFrame "HMsn1₃ Ml2● omol2↦". rewrite omo_insert_r_length omo_insert_r_write_op.
      iFrame "Hγmw2● Homom2₀ Homom2₁". iPureIntro. lia. }
    iDestruct (big_sepS_delete_2 with "[Res NMI BIGGlvl1] Hnodes2") as "Hnodes2".
    { repeat iExists _. iFrame "Tsn1 HMsn1 NMI BIGGlvl1 Res". done. }
    iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 Hγgn2 HkN2 HLP2 HLnode2 Hnodes2]") as "_".
    { repeat iExists _. iFrame "∗#%". done. }

    (* Get `OmoUBgen` resource *)
    iMod ("getUB1" with "[]") as "#UB1".
    { iFrame "Tsn1". iSplitR; [done|].
      repeat iExists _. iFrame "Tsn1". iSplitR; [repeat iExists _; iFrame "HMsn1"|].
      iSplitR; [done|]. iEval (rewrite decide_True; [|lia]).

      repeat iExists _. iFrame "HMsn1₃".
      iDestruct (mono_list_idx_own_get 0 with "Hγmw2◯") as "$"; [done|]. iSplitL; [|done].
      iExists _. iFrame "M⊢Mm1 UBl2". }

    (* Inv access *)
    iInv "SInv" as ">H" "Hclose".
    iDestruct "H" as (γkn3 γr3 γp3 γgn3 lb3 ub3 ML3 kN3) "(%nodes3 & %LP3 & %LPN3 & %NG3 & Hγg' & Hγr3 & Hγkn3 & Hγp3 & Hγgn3 &
      HkN3 & Hnodes3 & HLP3 & HLnode3 & #TNG3 & (%VALdom3 & %VALLP3 & %SubLPN3NG3 & %LPl3 & %LTlb3ub3))".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn3 γr3 γp3 γgn3 lb3 ub3 ML3. clear EQgname. iClear "Hγg'".

    have keyvkN3 : keyv ∈ dom kN3 by apply VALdom3; lia.
    rewrite elem_of_dom in keyvkN3. destruct keyvkN3 as [x HkN3keyv].
    iDestruct (big_sepM_lookup_acc with "HkN3") as "[H HkN3]"; [exact HkN3keyv|].
    iDestruct "H" as (?? Ek3 omok3 γkeyvg GL3) "([-> %EQlenGL3] & #GNγkeyv' & keyv↪γ' &
      Mkeyv● & GL3● & HGL3 & HBlinks3)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iDestruct (OmoGname_agree with "GNγkeyv GNγkeyv'") as %->. iClear "GNγkeyv'".

    iMod "AU" as (?) "[H [_ Commit]]".
    iDestruct "H" as (???????????) "(Hγg' & keyv↪γ' & Mkeyv●')".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iDestruct (OmoAuth_agree with "Mkeyv● Mkeyv●'") as %(_ & <- & <- & <-).
    iCombine "Mkeyv● Mkeyv●'" as "Mkeyv●".
    iDestruct (OmoAuth_Linearizable with "Mkeyv●") as %OMO_GOODk3.
    apply omo_stlist_length in OMO_GOODk3 as EQlenSTk3.

    set opId := length Ek3.
    set M' := {[opId]} ∪ M.
    set eVop := mkOmoEvent (Lookup true) V2 M'.

    iAssert (⌜ GL3 !! gen1 = Some (γgl1, (true, Vk1)) ∧ OmoUBgen omok3 M gen1 ⌝)%I
      with "[-]" as %[GL3gen1 UBomok3gen1].
    { iDestruct (mono_list_idx_own_get with "GL1◯") as "IDXgen1"; [exact HGL1gen1|].
      iDestruct (mono_list_auth_idx_lookup with "GL3● IDXgen1") as %GL3gen1.
      iSplitR; [done|].

      iDestruct "UB1" as (omo) "[omo◯ [%UBgen1 %LTgen1]]".
      iDestruct (OmoAuth_OmoSnapOmo with "Mkeyv● omo◯") as %PRE.
      iPureIntro. rewrite /OmoUBgen. intros e eM.
      apply UBgen1 in eM as H. destruct H as [eidx [He LT]].
      exists eidx. split; [|done].
      eapply lookup_omo_mono; done. }

    (* Insert a new event *)
    iDestruct (view_at_mono_2 _ V2 with "⊒M@V1") as "⊒M@V2"; [solve_lat|].
    iMod (OmoAuth_insert_ro_gen_no_Token with "Mkeyv● ⊒M@V2 []") as "(Mkeyv● & #⊒M'@V2 & _ & #opId✓eVop & RCOMMIT)".
    { have ? : step opId eVop (true, Vk1) (true, Vk1).
      { eapply per_key_step_Lookup; try done. subst eVop. simpl.
        clear -LeV0Vk1V1 LeV1Vl2V2. solve_lat. }
      iPureIntro. split_and!; try done.
      rewrite list_lookup_fmap GL3gen1. done. }

    set Ek3' := Ek3 ++ [eVop].
    set omok3' := omo_insert_r omok3 gen1 opId.

    iAssert (|==> OmoHbToken γkeyv γskeyv Ek3' omok3' GL3.*2 opId _ ∗
      [∗ list] li' ∈ (li1 :: p1),
        OmoHbSingletonS γr γgn γkeyv li'.(node) opId li'.(eid) ∗
        EdgeSetInv γr γgn li' (EdgeSetInvHb γkn γr γgn γkeyv li' opId))%I
            with "[Mkeyv●]" as ">[Mkeyv● #opId⊒li1p1]".
    { iDestruct (view_at_mono_2 _ V2 with "⊒li1p1@V1") as "⊒li1p1@V2"; [solve_lat|].
      iDestruct "⊒li1p1@V2" as "[[⊒li1@V2 EInv⊒li1@V2] ⊒p1@V2]".
      iMod (OmoHbSingletonS_new with "Mkeyv● opId✓eVop ⊒li1@V2") as "[Mkeyv● #opId⊒li1]"; [done|].
      iMod (EdgeSetInvHb_new with "Mkeyv● opId✓eVop EInv⊒li1@V2") as "[Mkeyv● #EInvopId⊒li1]"; [done|].
      iMod (OldestPathHb_new with "Mkeyv● opId✓eVop ⊒p1@V2") as "[Mkeyv● opId⊒p1]"; [done|].
      iModIntro. iFrame "opId⊒li1 EInvopId⊒li1 Mkeyv● opId⊒p1". }

    iDestruct (OmoHbToken_finish with "Mkeyv●") as "[Mkeyv● Mkeyv●']".

    have LTgen1 : gen1 < length omok3.
    { apply lookup_lt_Some in GL3gen1 as LT.
      rewrite -EQlenGL3 in LT. done. }

    (* Do an actual commit *)
    iMod ("Commit" $! false with "[$⊒V2 Mkeyv●' RCOMMIT]") as "HΦ".
    { iSplitL "Mkeyv●'"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
      - repeat iExists _. iFrame "HMl Iγh keyv↪γ". iFrame "#".
        iDestruct (view_at_elim with "⊒V2 ⊒M'@V2") as "$". done.
      - iPureIntro. clear -LeV0Vk1V1 LeV1Vl2V2. solve_lat. }

    (* Close the invariant *)
    iMod ("Hclose" with "[-HΦ †PL †SL PL↦ SL↦ SL₁↦]") as "_".
    { iNext. repeat iExists _.
      iFrame "Hγg Hγr3 Hγkn3 Hγp3 Hγgn3 Hnodes3 HLP3 HLnode3 TNG3". iSplitL.
      - iApply "HkN3". repeat iExists _. iFrame "GL3● HGL3 GNγkeyv keyv↪γ Mkeyv●".
        iSplit. { iPureIntro. split; [done|]. rewrite omo_insert_r_length. done. }

        iApply (HbLinks_insert_r with "HBlinks3"); [done|].
        repeat iExists _. iFrame "li1∈ESet OPli1 opId⊒li1p1".
        iDestruct (mono_list_idx_own_get with "GL1◯") as "$"; [done|].
        iDestruct (mono_list_idx_own_get with "links1◯") as "$"; [done|].

        iDestruct "li1∈ESet" as (??????) "(H1 & _ & H2 & _)".
        repeat iExists _. iFrame "H1 H2".
      - iPureIntro. split_and!; try done. }

    iModIntro. wp_if. wp_let. wp_op.

    iAssert (SL ↦∗ (#sn1 :: svl1))%I with "[SL↦ SL₁↦]" as "SL↦".
    { rewrite own_loc_na_vec_cons. iFrame. }
    wp_apply (wp_delete with "[$PL↦ †PL]"); [solve_ndisj|simpl;lia|..].
    { iLeft. rewrite LENpvl1 (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
    iIntros "_". wp_seq. wp_op.
    wp_apply (wp_delete with "[$SL↦ †SL]"); [solve_ndisj|lia|..].
    { iLeft. rewrite LENsvl1 (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
    iIntros "_". wp_pures. by iApply "HΦ". }

  (** `keyv` was not found during `queue_find`.
      Now allocate a new node and try to insert it. *)
  wp_if. wp_apply node_alloc_spec; [done|].
  iIntros (node2 nxt2) "(node2↦ & node2₁↦ & node2₂↦ & node2₃↦ & nxt2↦ & †node2 & †nxt2 & HMnode2 & HMnode2₃)".
  wp_let. wp_apply (queue_insert_next_set_spec with "[$node2₁↦ $nxt2↦ $SL↦]").
  { rewrite repeat_length. lia. } { lia. }
  iIntros "(node2₁↦ & nxt2↦ & SL↦)". wp_pures. rewrite shift_0.

  destruct pvl1 as [|pv1 pvl1]; [simpl in LENpvl1;lia|].
  destruct svl1 as [|sv1 svl1]; [simpl in LENsvl1;lia|]. simpl.
  iDestruct "BIGpvl1" as "[H BIGpvl1]".
  iDestruct "H" as (pn1 keyvpn1 Vkpn1 Glvlpn1 γpn1) "((-> & %LTkeyvpn1keyv & %Hγpn1 & %LeVkpn1V1) & HMpn1 & Tpn1 & ⊒Mpn1@V1)".
  iDestruct "Tpn1" as (γpn1') "Tpn1". iDestruct "HMpn1" as (genkpn1 nxtpn1) "HMpn1".
  iDestruct "BIGsvl1" as "[H BIGsvl1]".
  iDestruct "H" as (sn1 keyvsn1 Glvlsn1 γsn1 genksn1 Vksn1) "((-> & _ & %Hγsn1 & %LeVksn1V1 & %LTkeyvkeyvsn1) & HMsn1 & Tsn1 & ⊒Msn1@V1)".
  iDestruct "Tsn1" as (γsn1') "Tsn1". iDestruct "HMsn1" as (nxtsn1) "HMsn1".
  rewrite !own_loc_na_vec_cons.
  iDestruct "PL↦" as "[PL↦ PL₁↦]". iDestruct "SL↦" as "[SL↦ SL₁↦]".
  wp_read. wp_pures. rewrite shift_0. wp_read. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (! _)%E.

  (* Inv access to get non-atomic points-to resource *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn3 γr3 γp3 γgn3 lb3 ub3 ML3 kN3) "(%nodes3 & %LP3 & %LPN3 & %NG3 & Hγg' & Hγr3 & Hγkn3 & Hγp3 & Hγgn3 &
    HkN3 & Hnodes3 & HLP3 & HLnode3 & #TNG3 & (%VALdom3 & %VALLP3 & %SubLPN3NG3 & %LPl3 & %LTlb3ub3))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn3 γr3 γp3 γgn3 lb3 ub3 ML3. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr3 Tpn1") as %γpn1nodes3.
  iDestruct (big_sepS_elem_of_acc with "Hnodes3") as "[H Hnodes3]"; [exact γpn1nodes3|].
  iDestruct "H" as (??????) "(T & HM & (%EQ & %LeLENGlvlpn1 & %EQLENGlvlpn1 &
    %VALkeyvpn1 & %CONDkeyvpn1lb) & Res & NMI & BIGGlvlpn1)".
  iDestruct (NodeTracked'_agree_1 with "Tpn1 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMpn1 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".
  rewrite Hγpn1 in EQ. inversion EQ. subst γpn1'. clear EQ.

  iDestruct (NodeResource_dup with "Res") as "[Res Res']".
  iDestruct (view_at_mono_2 _ V1 with "Res'") as "Res'"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V1 Res'") as "(_ & _ & _ & (%q3 & _ & pn1₁↦ & _))".
  wp_read.

  (* Close the invariant *)
  iDestruct ("Hnodes3" with "[BIGGlvlpn1 Res NMI]") as "Hnodes3".
  { repeat iExists _. iFrame "Tpn1 HMpn1 Res BIGGlvlpn1 NMI". done. }
  iMod ("Hclose" with "[Hγr3 Hγkn3 Hγp3 Hγgn3 HkN3 HLP3 HLnode3 Hnodes3]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  (* Perform insertion on the bottom level *)
  iModIntro. iApply wp_hist_inv; [done|]. iIntros "#HistInv".
  wp_pures. rewrite shift_0. wp_bind (casʳᵃ(_,_,_))%E.

  (* Inv access *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn4 γr4 γp4 γgn4 lb4 ub4 ML4 kN4) "(%nodes4 & %LP4 & %LPN4 & %NG4 & Hγg' & Hγr4 & Hγkn4 & Hγp4 & Hγgn4 &
    HkN4 & Hnodes4 & HLP4 & HLnode4 & #TNG4 & (%VALdom4 & %VALLP4 & %SubLPN4NG4 & %LPl4 & %LTlb4ub4))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn4 γr4 γp4 γgn4 lb4 ub4 ML4. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr4 Tpn1") as %γpn1nodes4.
  iDestruct (big_sepS_delete with "Hnodes4") as "[H Hnodes4]"; [exact γpn1nodes4|].
  iDestruct "H" as (??????) "(T & HM & _ & Res & NMI & BIGGlvlpn1)".
  iDestruct (NodeTracked'_agree_1 with "Tpn1 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMpn1 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  rewrite list_lookup_fmap_Some in Hγpn1. des.
  rewrite list_lookup_fmap_Some in Hγpn1. des.
  destruct y0 as [[y' γspn1] γwpn1]. subst y. simpl in Hγpn0. subst y'.
  rename Hγpn1 into HGlvlpn10.

  iDestruct (big_sepL_lookup_acc with "BIGGlvlpn1") as "[H BIGGlvlpn1]"; [exact HGlvlpn10|]. simpl.
  iDestruct "H" as (El4 omol4 mol4 Vb4) "(Ml4● & omol4↦ & Hγwpn1● & #Linkl4 & Lastl4)".
  rewrite decide_True; [|lia].
  iDestruct (OmoAuth_Linearizable with "Ml4●") as %OMO_GOODl4.
  iDestruct (OmoSnapOmo_get with "Ml4●") as "#Ml4◯".

  iCombine "node2↦ node2₁↦ node2₂↦ node2₃↦ nxt2↦" as "node2↦".
  iDestruct (view_at_intro_incl with "node2↦ ⊒V1") as (V3) "(#⊒V3 & %LeV1V3 & node2↦@V3)".

  iDestruct (view_at_elim with "⊒V1 ⊒Mpn1@V1") as "⊒Mpn1". rewrite shift_0.
  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅ with "[$Ml4● $omol4↦ $⊒Mpn1 $⊒V3]"); try done; [solve_ndisj|].
  iIntros (b4 el4 genl4 vl4 Vl4 V4 mol4' omol4' eVl4 eVln4)
    "(Pures' & _ & #el4✓eVl4 & #eln4✓eVln4 & Ml4● & #⊒V4 & #⊒Mnp1'@V4 & omol4↦ & CASE)".
  iDestruct "Pures'" as %(Eqgenl4 & eVl4EV & LeV3V4).
  iDestruct "CASE" as "[(Pures & _) | [Pures Vw4]]".
  { (* CAS failed, retry the operation from the beginning *)
    iDestruct "Pures" as %(-> & NEqvl4 & -> & Homol4 & eVln4EV & eVln4SYNC).

    (* Close the invariant *)
    iDestruct ("BIGGlvlpn1" with "[Ml4● omol4↦ Hγwpn1● Lastl4]") as "BIGGlvlpn1".
    { repeat iExists _. rewrite shift_0. iFrame "Ml4● omol4↦".
      rewrite Homol4 omo_insert_r_write_op decide_True; [|lia].
      iFrame "Hγwpn1● Linkl4 Lastl4". }
    iDestruct (big_sepS_delete_2 with "[Res BIGGlvlpn1 NMI] Hnodes4") as "Hnodes4".
    { repeat iExists _. iFrame "Tpn1 HMpn1 Res BIGGlvlpn1 NMI". iPureIntro. split_and!; try done.
      rewrite !list_lookup_fmap HGlvlpn10. done. }
    iMod ("Hclose" with "[Hγr4 Hγkn4 Hγp4 Hγgn4 HkN4 HLP4 HLnode4 Hnodes4]") as "_".
    { repeat iExists _. iFrame "∗#%". done. }

    iDestruct (view_at_elim with "⊒V3 node2↦@V3") as "(node2↦ & node2₁↦ & node2₂↦ & node2₃↦ & nxt2↦)".
    iModIntro. wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_read.
    wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_let. wp_op.

    wp_apply (wp_delete with "[$nxt2↦ †nxt2]"); [solve_ndisj|..].
    { rewrite take_length Nat.min_l; [lia|]. lia. }
    { iLeft. rewrite take_length Nat.min_l; [|lia].
      rewrite (_: Z.to_nat (Z.of_nat TL + 1) = TL + 1); [|lia]. iFrame. }
    iIntros "_". wp_seq.
    wp_apply (wp_delete _ _ _ _ [ #keyv; #nxt2; #TL; #false]%V
      with "[node2↦ node2₁↦ node2₂↦ node2₃↦ †node2]"); [solve_ndisj|simpl;lia|..].
    { iSplitR "†node2"; [|iLeft; iFrame].
      rewrite !own_loc_na_vec_cons !shift_lblock_assoc own_loc_na_vec_nil. iFrame. }
    iIntros "_". wp_let.

    iCombine "PL↦ PL₁↦" as "PL↦". iCombine "SL↦ SL₁↦" as "SL↦". rewrite -!own_loc_na_vec_cons.
    by iApply ("IH" with "[] [] AU †PL †SL PL↦ SL↦"). }

  (* CAS success, commit `Insert` *)
  iClear "IH".
  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "Vw4" as (Vw4 (Eqmol4 & Homol4 & eVln4EV & eVln4SYNC & LeVl4V4 & NEqVl4V4 & NLeV4Vl4 & NEqV3V4 & ->)) "_".

  (* Prove that `pn1` is on the latest path from the head *)
  iDestruct "Lastl4" as (elf4 eVlf4 oloc4 tval4) "(#elf4✓eVlf4 & [%LASTelf4 %eVlf4EV] & pn1↪γp)".
  rewrite last_lookup' -omo_write_op_length Eqgenl4 in LASTelf4. inversion LASTelf4. subst elf4. clear LASTelf4.
  iDestruct (OmoEinfo_agree with "el4✓eVl4 elf4✓eVlf4") as %<-. iClear "elf4✓eVlf4".
  rewrite eVl4EV /= in eVlf4EV. inversion eVlf4EV. subst oloc4 tval4. clear eVlf4EV. simpl.
  iDestruct (ghost_map_lookup with "Hγp4 pn1↪γp") as %pn1LPN4.
  apply lookup_gset_to_gmap_Some in pn1LPN4 as [pn1LP4%VALLP4 _].
  apply elem_of_list_lookup in pn1LP4 as [idxpn1 Hidxpn1].
  have NZLP4 : length LP4 ≠ 0 by destruct LP4.

  (* Prove that `pn1` is not the last node in the latest path *)
  iDestruct "HLnode4" as "#HLnode4".
  iAssert (⌜ is_Some (LP4 !! (idxpn1 + 1)%nat) ⌝)%I with "[-]" as %[node4 Hnode4].
  { apply lookup_lt_Some in Hidxpn1 as LTidxpn1.
    destruct (decide (idxpn1 = length LP4 - 1)) as [->|NEQidxpn1]; last first.
    { iPureIntro. rewrite lookup_lt_is_Some. lia. }

    iDestruct "HLnode4" as (????) "[HMLnode %HLnode]".
    rewrite last_lookup' Hidxpn1 in HLnode. inversion HLnode. subst Lnode. clear HLnode.
    iDestruct (meta_agree with "HMpn1 HMLnode") as %EQmeta. inversion EQmeta. lia. }

  (* Access the invariant for `pn1` on the latest path *)
  rewrite -(take_drop idxpn1 LP4) (drop_S LP4 pn1); [|done].
  iDestruct (big_sepL_app with "HLP4") as "(HLP4l & HLP & HLP4r)".
  iDestruct ("HLP" $! node4 with "[]") as "H".
  { iPureIntro. rewrite lookup_app_r; [|lia].
    rewrite (_: length (take idxpn1 LP4) + 0 + 1 - length (take idxpn1 LP4) = 1); [|lia].
    simpl. rewrite lookup_drop (_: S idxpn1 + 0 = idxpn1 + 1); [|lia]. done. }
  iDestruct "H" as (? γl4 ??? keyv4 ? links4' ??) "(%&%& #Tpn1' & #Tnode4 & #elf✓eVlf & %eVlfEV & _ & Hγwpn1●' & %LASTelf &
    PBnode4 & %LASTlinks4' & #HMpn1' & #HMnode4 & %LTkeyvpn1keyv4 & LLILGel4)".
  iDestruct (NodeTracked'_agree_2 with "Tpn1 Tpn1'") as %<-. iClear "Tpn1'".
  iAssert (⌜ genk = genkpn1 ∧ keyv0 = keyvpn1 ∧ γw = γwpn1 ⌝)%I with "[-]" as %(-> & -> & ->); [|iClear "HMpn1'"].
  { iDestruct "HMpn1'" as (???) "[H %Hγw]".
    iDestruct (meta_agree with "HMpn1 H") as %EQmeta. inversion EQmeta. subst genk keyv0 Vk Glvl nxt. clear EQmeta.
    iPureIntro. split_and!; try done. rewrite list_lookup_fmap HGlvlpn10 in Hγw. inversion Hγw. done. }
  iDestruct (mono_list_auth_own_agree with "Hγwpn1● Hγwpn1●'") as %[_ <-].
  iCombine "Hγwpn1● Hγwpn1●'" as "Hγwpn1●".
  rewrite last_lookup' -omo_write_op_length Eqgenl4 in LASTelf. inversion LASTelf. subst elf. clear LASTelf.
  iDestruct (OmoEinfo_agree with "el4✓eVl4 elf✓eVlf") as %<-. iClear "elf✓eVlf".
  rewrite eVl4EV in eVlfEV. inversion eVlfEV. subst node4 tval Vmf. clear eVlfEV.
  iDestruct (NodeTracked'_agree_2 with "Tsn1 Tnode4") as %<-. iClear "Tnode4".
  iAssert (⌜ keyv4 = keyvsn1 ⌝)%I with "[]" as %->; [|iClear "HMnode4"].
  { iDestruct "HMnode4" as (????) "HM".
    iDestruct (meta_agree with "HMsn1 HM") as %EQmeta. inversion EQmeta. done. }

  (* Access per-key invariant for `keyv` *)
  have keyvkN4 : keyv ∈ dom kN4 by apply VALdom4; lia.
  rewrite elem_of_dom in keyvkN4. destruct keyvkN4 as [x HkN4keyv].
  iDestruct (big_sepM_delete with "HkN4") as "[H HkN4]"; [exact HkN4keyv|].
  iDestruct "H" as (?? Ek4 omok4 γkeyvg GL4) "([-> %EQlenGL4] & #GNγkeyv' & keyv↪γ' &
    Mkeyv● & GL4● & SBGL4 & HBLomok4)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
  iDestruct (OmoGname_agree with "GNγkeyv GNγkeyv'") as %->. iClear "GNγkeyv'".

  (* Take the other half ownership of per-key `OmoAuth` from AU *)
  iMod "AU" as (?) "[H [_ Commit]]".
  iDestruct "H" as (???????????) "(Hγg' & keyv↪γ' & Mkeyv●')".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
  iDestruct (OmoAuth_agree with "Mkeyv● Mkeyv●'") as %(_ & <- & <- & <-).
  iCombine "Mkeyv● Mkeyv●'" as "Mkeyv●".

  (* Get information from the link that we just read in CAS *)
  iDestruct (big_sepL_lookup with "Linkl4") as "H"; [exact Eqgenl4|].
  iDestruct "H" as (???????) "(el4✓eVl4' & [%eVl4EV' _] & _ & _ & HMnode3 & _ &
    (%LTlenGlvl3 & %LeVk3Vl4 & _) & %LTkeyvkeyv3 & ⊒el4@Vl4 & #EInv⊒el4 & el4↦ₗsn1 & LTBOel4 & BIGLTBO)".
  iDestruct (OmoEinfo_agree with "el4✓eVl4 el4✓eVl4'") as %<-. iClear "el4✓eVl4'".
  rewrite eVl4EV in eVl4EV'. inversion eVl4EV'. subst node' tval Vm. clear eVl4EV'.
  iAssert (⌜ keyv' = keyvsn1 ∧ Vk' = Vksn1 ∧ Glvl' = Glvlsn1 ⌝)%I with "[]" as %(-> & -> & ->); [|iClear "HMnode3"].
  { iDestruct "HMnode3" as (??) "HM".
    iDestruct (meta_agree with "HMsn1 HM") as %EQmeta. inversion EQmeta. done. }

  (* Obtain the latest abstract state for `keyv` *)
  rewrite (Zseq_split keyvpn1 (keyv - 1) (keyvsn1 - 1)); [|lia..].
  rewrite (_: (keyv - 1 + 1 = keyv)%Z); [|lia].
  iDestruct (big_sepL_app with "LLILGel4") as "[BIG_LLILG1 BIG_LLILG2]".
  rewrite (_: Zseq keyv (keyvsn1 - 1) = keyv :: Zseq (keyv + 1) (keyvsn1 - 1)); last first.
  { rewrite (Zseq_split keyv keyv (keyvsn1 - 1)); [|lia|lia].
    rewrite {1}/Zseq (_: Z.to_nat (keyv - keyv + 1) = 1); [|lia].
    rewrite /= (_: (0%nat + keyv)%Z = keyv); [|lia]. done. }
  iDestruct "BIG_LLILG2" as "[H BIG_LLILG2]". iDestruct "H" as (GL4') "[LLILG %LASTGL4st]".
  iDestruct "LLILG" as (????? links4) "(#keyv↪γ' & #GNγkeyv' & GL4●' & %LASTGL4 & links4● & %LASTlinks4 & _)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
  iDestruct (OmoGname_agree with "GNγkeyv GNγkeyv'") as %<-. iClear "GNγkeyv'".
  iDestruct (mono_list_auth_own_agree with "GL4● GL4●'") as %[_ <-]. iCombine "GL4● GL4●'" as "GL4●".
  rewrite decide_False in LASTGL4st; [|lia]. rewrite fmap_last LASTGL4 in LASTGL4st.
  destruct LASTGL4st as [Vk4 [EQ LeVk4Vl4]]. inversion EQ. subst st. clear EQ.

  (* Insert a new `Insert` event *)
  set opId := length Ek4.
  set M' := {[opId]} ∪ M.
  set eVop := mkOmoEvent Insert V4 M'.

  iDestruct (view_at_mono_2 _ V4 with "⊒M@V1") as "⊒M@V4"; [solve_lat|].
  iMod (OmoAuth_insert_last_no_Token with "Mkeyv● ⊒M@V4 []") as "(Mkeyv● & #⊒M'@V4 & #opId✓eVop & _ & WCOMMIT)".
  { have ? : step opId eVop (false, Vk4) (true, V4).
    { apply per_key_step_Insert; try done; solve_lat. }
    iPureIntro. split_and!; try done. rewrite fmap_last LASTGL4. done. }

  (* Create append_only_loc resource for the new node *)
  iDestruct "node2↦@V3" as "(node2↦@V3 & node2₁↦@V3 & node2₂↦@V3 & node2₃↦@V3 & nxt2↦@V3)".
  destruct (decide (node2 ∈ dom NG4)) as [INnode2|NINnode2].
  { rewrite elem_of_dom in INnode2. destruct INnode2 as [x Hx].
    iDestruct (big_sepM_lookup with "TNG4") as "Tx"; [exact Hx|].
    iDestruct (ReachableInv_NodeTracked' with "Hγr4 Tx") as %INx.

    destruct (decide (x = γpn1)) as [->|NEQx].
    - iDestruct (NodeTracked'_agree_1 with "Tx Tpn1") as %->.
      iMod (meta_set _ _ (genkpn1, keyv, Vkpn1, Glvlpn1, nxtpn1) nroot with "HMnode2") as "#HM"; [solve_ndisj|].
      iDestruct (meta_agree with "HMpn1 HM") as %EQmeta. inversion EQmeta. lia.
    - iDestruct (big_sepS_elem_of _ _ x with "Hnodes4") as "H"; [set_solver +INx NEQx|].
      iDestruct "H" as (??????) "(#T & #HM & [%Hx' _] & _)".
      iDestruct (NodeTracked'_agree_1 with "Tx T") as %<-. iClear "T".
      iMod (meta_set _ _ (genk, keyv0, Vk, @nil (gname * gname* gname), nxt) nroot with "HMnode2") as "#HM'"; [solve_ndisj|].
      iDestruct (meta_agree with "HM HM'") as %EQmeta. inversion EQmeta. subst Glvl. done. }

  iAssert (|==> ∃ Glvl2 γln2 γwn2,
    ⌜ (length Glvl2 = TL + 1)%nat ∧ Glvl2.*1.*1 !! 0 = Some γln2 ∧ γln2 ∉ nodes4
    ∧ Glvl2.*2 !! 0 = Some γwn2 ⌝ ∗ ⎡mono_list_auth_own γwn2 (1/2)%Qp [0]⎤ ∗
    ([∗ list] gen↦glvl ∈ Glvl2,
      ∃ eVl svl, ⌜ (#sn1 :: svl1) !! gen = Some svl ⌝ ∗
        OmoAuth glvl.1.1 glvl.1.2 (1/2)%Qp [eVl] (omo_append_w [] 0 []) [(0, (svl, V4))] _ ∗
        @{V4} append_only_loc (nxt2 >> gen) glvl.1.1 ∅ cas_only ∗
        match gen with
        | 0 => ⎡mono_list_auth_own glvl.2 (1/2)%Qp [0]⎤
        | S _ => ⎡mono_list_auth_own glvl.2 1%Qp [0]⎤
        end) ∗
    [∗ list] gen↦glvl ∈ Glvl2,
      ∃ eVl svl, ⌜ (#sn1 :: svl1) !! gen = Some svl ⌝ ∗
        OmoEinfo glvl.1.1 0 eVl ∗ ⌜ eVl.(type) = WriteE (svl, V4) ⌝ ∗
        @{V4} OmoEview glvl.1.1 {[0]})%I with "[nxt2↦@V3]" as ">H".
  { iDestruct (view_at_mono_2 _ V4 with "nxt2↦@V3") as "nxt2↦@V4"; [solve_lat|].
    iInduction TL as [|TL] "IH".
    - rewrite /= take_0 own_loc_na_vec_singleton. iClear "#".

      iAssert (|==> @{V4} (∃ γln2 γlsn2 V4' eVl, ⌜ γln2 ∉ nodes4 ⌝ ∗ ⊒V4' ∗
        OmoAuth γln2 γlsn2 (1/2)%Qp [eVl] (omo_append_w [] 0 []) [(0, (#sn1, V4'))] _ ∗ OmoEview γln2 {[ 0 ]} ∗
        append_only_loc nxt2 γln2 ∅ cas_only ∗ OmoEinfo γln2 0 eVl ∗ ⌜ eVl.(type) = WriteE (#sn1, V4') ∧ V4 ⊑ V4' ⌝))%I
          with "[nxt2↦@V4]" as ">H".
      { iAssert (@{V4} ⊒V4)%I with "[]" as "⊒V4@V4"; [done|].
        iCombine "nxt2↦@V4 ⊒V4@V4" as "Res".
        rewrite -view_at_bupd. iApply (view_at_mono with "Res"); [done|].
        iIntros "[nxt2↦ #⊒V4]".
        iMod (append_only_loc_cas_only_from_na_rel_cofinite nodes4 with "⊒V4 nxt2↦") as (γln2 γls2 V4' eVl)
          "(%NINγln2 & #⊒V4' & Mn2● & [#⊒Mn2@V4' #⊒V4@V4'] & omon2↦ & _ & #el✓eVl & [%eVlEV _])"; [done|].
        iModIntro. repeat iExists _. iSplit; [iPureIntro; exact NINγln2|].
        iDestruct (view_at_elim with "⊒V4' ⊒Mn2@V4'") as "⊒Mn2".
        iFrame "⊒V4' Mn2● ⊒Mn2 omon2↦ el✓eVl".
        rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V4@V4'" as %?. done. }
      iDestruct "H" as (γln2 γlsn2 V4' eVl0) "(%NINγln2 & #⊒V4'@V4 & Mn2● & #⊒Mn2@V4 & omon2↦ & #e0✓eVl0 & [%eVl0EV %LeV4V4'])".
      iAssert (⌜ V4' = V4 ⌝)%I with "[]" as %->.
      { iDestruct (view_at_unfold with "⊒V4'@V4") as "H". rewrite monPred_at_in. iDestruct "H" as %?. solve_lat. }
      rewrite !view_at_objective_iff.

      iMod (mono_list_own_alloc [0]) as (γwn2) "[[Hγwn2 Hγwn2'] _]".
      iModIntro. iExists [(γln2, γlsn2, γwn2)],γln2,γwn2. iSplit; [done|]. iFrame "Hγwn2'". iSplitL.
      + iApply big_sepL_singleton. repeat iExists _. rewrite shift_0 /=. iFrame "Mn2● omon2↦ Hγwn2". done.
      + iApply big_sepL_singleton. repeat iExists _. iFrame "⊒Mn2@V4 e0✓eVl0". done.
    - rewrite (_: S TL + 1 = S (TL + 1)); [|lia].
      have [sv Hsv] : is_Some ((#sn1 :: svl1) !! (TL + 1)).
      { rewrite lookup_lt_is_Some cons_length /=.
        rewrite cons_length /= in LENsvl1. lia. }
      erewrite take_S_r; [|done]. rewrite own_loc_na_vec_app own_loc_na_vec_singleton.
      rewrite take_length Nat.min_l; [|by apply lookup_lt_Some in Hsv; lia].
      iDestruct "nxt2↦@V4" as "[H nxt2↦@V4]".
      iMod ("IH" with "[] H") as "H". { iPureIntro. lia. }
      iDestruct "H" as (Glvl2 γln2 γwn2) "((%LENGlvl2 & %Hγln2 & %NINγln2 & %Hγwn2) & Hγw2● & BIG1 & BIG2)".

      iAssert (∃ (nv : loc), ⌜ sv = #nv ⌝)%I with "[]" as %[nv EQsv]; [|iClear "#"].
      { iDestruct (big_sepL_lookup _ _ TL with "BIGsvl1") as "H".
        { rewrite (_: TL + 1 = S TL) in Hsv; [|lia]. simpl in Hsv. done. }
        iDestruct "H" as (??????) "[[-> _] _]". iExists _. done. }

      iAssert (|==> @{V4} (∃ γln2' γlsn2' V4' eVl, ⌜ γln2' ∉ nodes4 ⌝ ∗ ⊒V4' ∗
        OmoAuth γln2' γlsn2' (1/2)%Qp [eVl] (omo_append_w [] 0 []) [(0, (sv, V4'))] _ ∗ OmoEview γln2' {[ 0 ]} ∗
        append_only_loc (nxt2 >> (TL + 1)) γln2' ∅ cas_only ∗ OmoEinfo γln2' 0 eVl ∗ ⌜ eVl.(type) = WriteE (sv, V4') ∧ V4 ⊑ V4' ⌝))%I
          with "[nxt2↦@V4]" as ">H".
      { iAssert (@{V4} ⊒V4)%I with "[]" as "⊒V4@V4"; [done|].
        iCombine "nxt2↦@V4 ⊒V4@V4" as "Res".
        rewrite -view_at_bupd. iApply (view_at_mono with "Res"); [done|].
        iIntros "[nxt2↦ #⊒V4]". subst sv.
        iMod (append_only_loc_cas_only_from_na_rel_cofinite nodes4 with "⊒V4 nxt2↦") as (γln2' γls2' V4' eVl)
          "(%NINγln2' & #⊒V4' & Mn2● & [#⊒Mn2@V4' #⊒V4@V4'] & omon2↦ & _ & #el✓eVl & [%eVlEV _])"; [done|].
        iModIntro. repeat iExists _. iSplit; [iPureIntro; exact NINγln2'|].
        iDestruct (view_at_elim with "⊒V4' ⊒Mn2@V4'") as "⊒Mn2".
        iFrame "⊒V4' Mn2● ⊒Mn2 omon2↦ el✓eVl".
        rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V4@V4'" as %?. done. }
      iDestruct "H" as (γln2' γlsn2' V4' eVl0) "(%NINγln2' & #⊒V4'@V4 & Mn2● & #⊒Mn2@V4 & omon2↦ & #e0✓eVl0 & [%eVl0EV %LeV4V4'])".
      iAssert (⌜ V4' = V4 ⌝)%I with "[]" as %->.
      { iDestruct (view_at_unfold with "⊒V4'@V4") as "H". rewrite monPred_at_in. iDestruct "H" as %?. solve_lat. }
      rewrite !view_at_objective_iff.

      iMod (mono_list_own_alloc [0]) as (γwn2') "[Hγwn2'● _]".
      iModIntro. iExists (Glvl2 ++ [(γln2', γlsn2', γwn2')]),γln2,γwn2.
      iFrame "Hγw2●". iSplit; last iSplitR "BIG2".
      + iPureIntro. rewrite app_length /=. split_and!; try done.
        * lia.
        * rewrite !fmap_app lookup_app_l; [done|]. rewrite !fmap_length. lia.
        * rewrite !fmap_app lookup_app_l; [done|]. rewrite !fmap_length. lia.
      + iApply big_sepL_snoc. iFrame "BIG1".
        repeat iExists _. rewrite LENGlvl2. iFrame "Mn2● omon2↦".
        rewrite {2}(_: TL + 1 = S TL); [|lia]. iFrame "Hγwn2'●". done.
      + iApply big_sepL_snoc. iFrame "BIG2".
        repeat iExists _. iFrame "e0✓eVl0 ⊒Mn2@V4".
        rewrite LENGlvl2. done. }
  iDestruct "H" as (Glvl2 γln2 γwn2) "((%LENGlvl2 & %Hγln2 & %NINγln2 & %Hγwn2) & Hγwn2● & BIG1Glvl2 & #BIG2Glvl2)".
  iMod (meta_set _ _ (length GL4, keyv, V4, Glvl2, nxt2) nroot with "HMnode2") as "#HMnode2"; [solve_ndisj|].

  iAssert (|==> @{V4} (∃ γm2 γms2 V4' eVm2, ⊒V4' ∗
    OmoAuth γm2 γms2 (1/2)%Qp [eVm2] (omo_append_w [] 0 []) [(0, (#false, V4'))] _ ∗ OmoEview γm2 {[ 0 ]} ∗
    append_only_loc (node2 >> 3) γm2 ∅ cas_only ∗ OmoEinfo γm2 0 eVm2 ∗ ⌜ eVm2.(type) = WriteE (#false, V4') ∧ V4 ⊑ V4' ⌝))%I
    with "[node2₃↦@V3]" as ">H".
  { iDestruct (view_at_mono_2 _ V4 with "node2₃↦@V3") as "node2₃↦@V4"; [solve_lat|].
    iAssert (@{V4} ⊒V4)%I with "[]" as "⊒V4@V4"; [done|].
    iCombine "node2₃↦@V4 ⊒V4@V4" as "RES".
    rewrite -view_at_bupd. iApply (view_at_mono with "RES"); [done|].
    iIntros "[pts #⊒V4]".
    iMod (append_only_loc_cas_only_from_na_rel_cofinite ∅ with "⊒V4 pts") as (γm2 γms2 V4' eVm2)
      "(_ & #⊒V4' & Mm2● & [#⊒Mm2@V4' #⊒V4@V4'] & omom2↦ & _ & #em2✓eVm2 & [%eVm2EV _])"; [done|].
    iModIntro. repeat iExists _.
    iDestruct (view_at_elim with "⊒V4' ⊒Mm2@V4'") as "⊒Mm2".
    iFrame "⊒V4' Mm2● ⊒Mm2 omom2↦ em2✓eVm2".
    rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V4@V4'" as %?. done. }
  iDestruct "H" as (????) "(#⊒V4'@V4 & Mm2● & #⊒Mm2@V4 & omom2↦ & #em2✓eVm2 & [%eVm2EV %LeV4V4'])".
  iAssert (⌜ V4' = V4 ⌝)%I with "[-]" as %->; [|iClear "⊒V4'@V4"; clear LeV4V4'].
  { iEval (rewrite view_at_unfold monPred_at_in) in "⊒V4'@V4".
    iDestruct "⊒V4'@V4" as %LeV4'V4. iPureIntro. solve_lat. }
  iEval (rewrite view_at_objective_iff) in "Mm2● em2✓eVm2".
  iMod (mono_list_own_alloc [0]) as (γmw2) "[Hγmw2● #Hγmw2◯]".
  iMod (meta_set _ _ (γm2, γms2, γmw2) nroot with "HMnode2₃") as "#HMnode2₃"; [solve_lat|].

  set Ek4' := Ek4 ++ [eVop].
  set omok4' := omo_append_w omok4 opId [].
  set stlistk4' := GL4.*2 ++ [(true, V4)].
  set li4l := Link γpn1 (length El4).
  set li4r := Link γln2 0.

  (* Update ghost resources *)
  iMod (mono_list_own_alloc [li4r]) as (γkg4) "[[Hγkg4 Hγkg4'] #Hγkg4◯]".
  set GL4' := GL4 ++ [(γkg4, (true, V4))].
  iDestruct (mono_list_lb_own_get with "GL4●") as "#GL4◯".
  iMod (mono_list_auth_own_update GL4' with "GL4●") as "[[GL4● GL4●'] #GL4'◯]"; [by apply prefix_app_r|].
  iMod (mono_list_auth_own_update (omo_write_op omol4') with "Hγwpn1●") as "[[Hγwpn1● Hγwpn1●'] #Hγwpn1◯]".
  { rewrite Homol4 omo_append_w_write_op. by apply prefix_app_r. }

  iMod (ghost_map_insert node2 0 with "Hγp4") as "[Hγp4 node2↪γp]".
  { rewrite lookup_gset_to_gmap_None. set_solver +NINnode2 SubLPN4NG4. }

  (* Update resources for reachability analysis *)
  iDestruct (ReachableInv_NodeTracked' with "Hγr4 Tγh") as %γhnodes4.
  iDestruct (OmoLt_get_append_w _ _ _ _ _ _ (length El4) with "[Ml4●] el4✓eVl4") as "#el4<eln4".
  { rewrite -lookup_omo_wr_event in Eqgenl4. eapply lookup_omo_event_valid in Eqgenl4; [|done].
    unfold not. intros. subst el4. rewrite lookup_lt_is_Some in Eqgenl4. lia. }
  { rewrite Homol4. iFrame. }
  iPoseProof "Tpn1" as "[Tpn1inner _]".
  iDestruct (ShadowedBy_overwrite with "Tpn1inner el4<eln4") as "#el4←eln4".

  iDestruct (NodeResource_dup with "Res") as "[Res Res']".
  iDestruct "Res'" as "[(%pn1p & #OPpn1@Vkpn1 & #⊒pn1p@Vkpn1) _]".
  iDestruct (view_at_mono_2 _ V4 with "OPpn1@Vkpn1") as "OPpn1@V4"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V4 OPpn1@V4") as "OPpn1". iClear "OPpn1@Vkpn1 OPpn1@V4".
  have [[[x γlsn2] y] H0Glvl2] : is_Some (Glvl2 !! 0) by rewrite lookup_lt_is_Some; lia.
  rewrite !list_lookup_fmap H0Glvl2 in Hγln2. inversion Hγln2. subst x. clear Hγln2.
  rewrite !list_lookup_fmap H0Glvl2 in Hγwn2. inversion Hγwn2. subst y. clear Hγwn2.

  iDestruct (big_sepL_lookup_acc _ _ 0 with "BIG1Glvl2") as "[H BIG1Glvl2]"; [done|].
  iDestruct "H" as (??) "(H1 & H2 & omon2↦ & H4)".

  iMod (new_link_to_new_node γln2 with "Hγr4 [] OPpn1 eln4✓eVln4 []")
    as "(Hγr4 & #Tnode2inner & #OPnode2 & PBnode2 & #eln4↦ₗγln2)"; [done|by rewrite eVln4EV|]. simpl.
  iDestruct ("BIG1Glvl2" with "[H1 H2 omon2↦ H4]") as "BIG1Glvl2". { repeat iExists _. iFrame "H1 H2 omon2↦ H4". }
  iDestruct (ShadowedBy_insert _ _ _ li4r with "el4←eln4 PBnode2") as "#el4←li4r"; [done|].
  set NG4' := <[node2 := γln2]> NG4.
  iAssert (|==> ⎡ghost_map_auth γgn 1 NG4'⎤ ∗ NodeTracked' γr γgn γln2 node2)%I with "[Hγgn4]" as ">[Hγgn4 #Tnode2]".
  { iMod (ghost_map_insert_persist node2 γln2 with "Hγgn4") as "[Hγgn4 #H]"; [by rewrite -not_elem_of_dom|].
    iModIntro. iFrame "Hγgn4". iFrame "Tnode2inner H". }

  iPoseProof "Tsn1" as "[Tsn1inner _]".
  iDestruct (big_sepL_lookup _ _ 0 with "BIG2Glvl2") as "H"; [done|].
  iDestruct "H" as (eV0n2 ?) "(%EQ & e0n2✓eV0n2 & %eV0n2EV & ⊒Mn2@V4)". inversion EQ. subst svl2. clear EQ. simpl.
  iMod (new_link_to_existing_node with "PBnode4 [] el4←li4r e0n2✓eV0n2 [] Tsn1inner ")
    as "[PBnode4 #li4r↦ₗsn1]"; [done|by rewrite eV0n2EV|].

  (* Create necessary resources for closing the invariant *)
  iDestruct (view_at_mono_2 _ V4 with "⊒el4@Vl4") as "⊒el4@V4"; [solve_lat|].
  iDestruct (view_at_mono_2 _ V4 with "EInv⊒el4") as "EInv⊒el4'"; [solve_lat|].

  iMod (LastLinkInLastGen_update' _ keyvpn1 _ keyvsn1
    with "HkN4 Hγkn4 el4✓eVl4 Tpn1 [] el4←eln4 ⊒el4@V4 [] [] BIG_LLILG1 EInv⊒el4'") as "H".
  { lia. } { lia. } 2: lia. 2: { rewrite eVl4EV. done. }
  2: { iExists _. iFrame "Tpn1". repeat iExists _. iFrame "HMpn1". } { done. }
  { repeat iExists _. iFrame "HMpn1". } { repeat iExists _. iFrame "HMsn1". }
  iDestruct "H" as "(HkN4 & Hγkn4 & BIG_LLILG1 & #BIG_EInvSeen1)".

  iMod (LastLinkInLastGen_update' _ keyvpn1 _ keyvsn1
    with "HkN4 Hγkn4 el4✓eVl4 Tpn1 [] el4←li4r ⊒el4@V4 [] [] BIG_LLILG2 EInv⊒el4'") as "H".
  { lia. } { lia. } 2: lia. 2: { rewrite eVl4EV. done. }
  2: { iExists _. iFrame "Tnode2". repeat iExists _. iFrame "HMnode2". } { lia. }
  { repeat iExists _. iFrame "HMpn1". } { repeat iExists _. iFrame "HMsn1". }
  iDestruct "H" as "(HkN4 & Hγkn4 & BIG_LLILG2 & #BIG_EInvSeen2)".

  iAssert ([∗ list] keyv'' ∈ Zseq (keyvpn1 + 1) (keyv - 1),
    ∃ gen V, LinkTrackedByOMO γkn γpn1 (length El4) keyv'' gen (false, V) ∗ ⌜ V ⊑ V4 ⌝)%I
      with "[-]" as "#LTBO1".
  { rewrite (Zseq_split keyvpn1 keyvpn1 (keyv - 1)); [|lia..].
    iDestruct (big_sepL_app with "BIG_LLILG1") as "[_ H]".
    iApply (big_sepL_impl with "H"). iModIntro. iIntros (idx k Hk) "H".
    iDestruct "H" as (GL) "[H %LASTGLst]".
    apply lookup_Zseq_Some in Hk.
    rewrite decide_False in LASTGLst; [|lia].
    des. iDestruct (LastLInkInLastGen_LinkTrackedByOMO with "H") as "H"; [done|].
    iExists _,_. iFrame "H". iPureIntro. solve_lat. }

  iAssert ([∗ list] keyv'' ∈ Zseq (keyv + 1) (keyvsn1 - 1),
    ∃ gen V, LinkTrackedByOMO γkn γln2 0 keyv'' gen (false, V) ∗ ⌜ V ⊑ V4 ⌝)%I
      with "[-]" as "#LTBO2".
  { iApply (big_sepL_impl with "BIG_LLILG2"). iModIntro. iIntros (idx k Hk) "H".
    iDestruct "H" as (GL) "[H %LASTGLst]".
    apply lookup_Zseq_Some in Hk.
    rewrite decide_False in LASTGLst; [|lia].
    des. iDestruct (LastLInkInLastGen_LinkTrackedByOMO with "H") as "H"; [done|].
    iExists _,_. iFrame "H". iPureIntro. solve_lat. }

  iAssert (@{V4} EdgeSetInv γr γgn li4l (EdgeSetInvSeen γkn γr γgn li4l))%I
    with "[-]" as "#EInvli4l".
  { repeat iExists _. iFrame "eln4✓eVln4 Tpn1 BIG_EInvSeen1".
    rewrite eVln4EV. iSplit; [done|]. iSplit.
    - repeat iExists _. iFrame "HMpn1". done.
    - repeat iExists _. iFrame "HMnode2". done. }

  iMod (mono_list_auth_own_into_pown with "links4●") as "#links4●".

  destruct (decide (Link γpn1 el4 = li4r)) as [EQli4r|NEQli4r].
  { inversion EQli4r. subst γpn1 el4.
    iDestruct (OmoEinfo_agree with "el4✓eVl4 e0n2✓eV0n2") as %<-.
    rewrite eV0n2EV in eVl4EV. inversion eVl4EV. done. }
  iDestruct (EdgeSetInvSeen_get_insert (Link γln2 0) keyv keyvpn1 keyvsn1 with "keyv↪γ GNγkeyv GL4● SBGL4 links4● Hγkg4
    EInv⊒el4' el4✓eVl4 Tpn1 [] [] ⊒el4@V4") as "#EInvSeenli4r".
  { done. } { done. } { rewrite eVl4EV. done. } { lia. } { done. }
  { repeat iExists _. iFrame "HMpn1". } { repeat iExists _. iFrame "HMsn1". }

  iAssert (@{V4} EdgeSetInv γr γgn li4r (EdgeSetInvSeen γkn γr γgn li4r))%I with "[-]" as "#EInvli4r".
  { repeat iExists _. iFrame "e0n2✓eV0n2 Tnode2". rewrite eV0n2EV. iSplit; [done|].
    iSplitR; last iSplitR.
    - repeat iExists _. iFrame "HMnode2". done.
    - repeat iExists _. iFrame "HMsn1". done.
    - rewrite (_: Zseq keyv (keyvsn1 - 1) = keyv :: Zseq (keyv + 1) (keyvsn1 - 1)); last first.
      { rewrite (Zseq_split keyv keyv (keyvsn1 - 1)); try lia.
        rewrite {1}/Zseq (_: Z.to_nat (keyv - keyv + 1) = 1); [|lia]. done. }
      simpl. iFrame "EInvSeenli4r BIG_EInvSeen2". }

  iAssert (GenLinkPrevInv γkeyvg (length GL4) 0 li4r (λ li', ShadowedBy γr li' li4r))%I with "[-]" as "#SBli4r".
  { repeat iExists _. iFrame "GL4'◯ Hγkg4◯". iSplit; last iSplit; last iSplit.
    { rewrite lookup_app_1_eq. done. } { done. } { done. }

    destruct (decide (length GL4 = 1)) as [EQlenGL4₁|NEQlenGL4₁].
    { iAssert (⌜ GL4 = [(γgl, (false, Vk4))] ⌝)%I with "[-]" as %->.
      { destruct GL4 as [|x GL4]; [done|]. destruct GL4; [|done].
        inversion LASTGL4. subst x. done. }

      iApply big_sepL_singleton.
      repeat iExists _. iFrame "links4●". iSplitR; [done|].
      iApply big_sepL_forall. iIntros (i li Hi).
      apply lookup_lt_Some in Hi as LTi.
      destruct (decide (i = length links4 - 1)) as [->|NEQi].
      { rewrite -last_lookup' LASTlinks4 in Hi. inversion Hi. subst li. clear Hi.
        iFrame "el4←li4r". }

      iEval (rewrite /GenLink_ShadowedBy big_sepL_singleton) in "SBGL4".
      iDestruct "SBGL4" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st. clear EQ.
      iDestruct "Cond" as (?) "[links● BIG]".
      iDestruct (mono_list_auth_own_pown_agree with "links● links4●") as %[_ ->].

      rewrite last_lookup' in LASTlinks4.
      iDestruct (big_sepL_lookup with "BIG") as "[#GInv _]"; [exact LASTlinks4|].
      iDestruct "GInv" as (GL ?? links) "(GL◯ & %HGL & links◯ & %Hlinks & BIG & _)".
      iDestruct (mono_list_idx_own_get with "GL◯") as "IDX"; [exact HGL|].
      iDestruct (mono_list_auth_idx_lookup with "GL4● IDX") as %Hlookup. iClear "IDX".
      rewrite lookup_app_l in Hlookup; [|lia]. inversion Hlookup. subst γgl0 st. clear Hlookup.

      have [li' Hi'] : is_Some (links !! i).
      { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hlinks. lia. }
      iDestruct (mono_list_idx_own_get with "links◯") as "IDX"; [exact Hi'|].
      iDestruct (mono_list_auth_pown_idx_lookup with "links4● IDX") as %Hlookup. iClear "IDX".
      rewrite Hi in Hlookup. inversion Hlookup. subst li'. clear Hlookup.

      iDestruct (big_sepL_lookup _ _ i with "BIG") as "li←el4".
      { rewrite lookup_take_Some. split; [done|]. lia. }
      iApply (ShadowedBy_trans with "li←el4 el4←li4r"). }

    rewrite last_lookup' in LASTGL4. apply lookup_lt_Some in LASTGL4 as LTlenGL4.
    iAssert (⌜ ∃ Vst, GL4 !! (length GL4 - 2) = Some (γgl, (true, Vst)) ⌝)%I with "[-]" as %[Vst pLASTGL4].
    { iDestruct (big_sepL_lookup with "SBGL4") as "H"; [exact LASTGL4|].
      iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st. clear EQ.
      iEval (rewrite decide_True; [|split; [done|lia]]) in "Cond".
      iDestruct "Cond" as (?) "#IDX".
      iDestruct (mono_list_auth_idx_lookup with "GL4● IDX") as %Hlookup.
      rewrite (_: length GL4 - 1 - 1 = length GL4 - 2) in Hlookup; [|lia].
      rewrite lookup_app_l in Hlookup; [|lia].
      iPureIntro. eexists. done. }

    iDestruct (big_sepL_lookup with "SBGL4") as "H"; [exact pLASTGL4|].
    iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st. clear EQ.
    iDestruct "Cond" as (?) "[links● BIG]".
    iDestruct (mono_list_auth_own_pown_agree with "links● links4●") as %[_ ->].
    iDestruct (big_sepL_lookup with "BIG") as "[H _]"; [by rewrite last_lookup' in LASTlinks4; exact LASTlinks4|].
    iDestruct "H" as (????) "(H1 & %H1 & H2 & %H2 & BIG1 & BIG2)".
    iDestruct (mono_list_auth_lb_valid with "GL4● H1") as %[_ PREGL].
    iDestruct (mono_list_idx_own_get with "H1") as "IDX"; [done|].
    iDestruct (mono_list_auth_idx_lookup with "GL4● IDX") as %HGL.
    have NZGL4 : length GL4 ≠ 0 by destruct GL4.
    rewrite lookup_app_1_ne in HGL; [|lia]. rewrite pLASTGL4 in HGL.
    inversion HGL. subst γgl0 st. clear HGL.
    iDestruct (mono_list_auth_pown_lb_valid with "links4● H2") as %PRElinks.

    rewrite take_app_length. iApply big_sepL_forall. iIntros (i x Hx).
    apply lookup_lt_Some in Hx as LTi.
    destruct (decide (length GL4 - 2 ≤ i)) as [CONDi|CONDi].
    - destruct x as [γgl' st'].
      have EQ : γgl' = γgl.
      { destruct (decide (i = length GL4 - 1)) as [->|NEQi].
        - rewrite LASTGL4 in Hx. inversion Hx. subst γgl'. done.
        - have EQ : i = length GL4 - 2 by lia. subst i.
          rewrite pLASTGL4 in Hx. inversion Hx. subst γgl'. done. }
      subst γgl'.

      repeat iExists _. iFrame "links4●". iSplitR; [done|].
      iApply big_sepL_forall. iIntros (j y Hy). apply lookup_lt_Some in Hy as LTj.
      destruct (decide (j = length links4 - 1)) as [->|NEQj].
      { rewrite -last_lookup' LASTlinks4 in Hy. inversion Hy. subst y. clear Hy. done. }

      iDestruct (big_sepL_lookup _ _ j with "BIG1") as "H".
      { rewrite lookup_take_Some. split; [|lia].
        eapply prefix_lookup_inv; try done.
        rewrite lookup_lt_is_Some. apply lookup_lt_Some in H2. lia. }
      iApply (ShadowedBy_trans with "H el4←li4r").
    - iDestruct (big_sepL_lookup _ _ i with "BIG2") as "H".
      { rewrite lookup_take_Some. split; [|lia].
        have Hx' : GL4' !! i = Some x by rewrite lookup_app_1_ne; [|lia].
        eapply prefix_lookup_inv; try done.
        rewrite lookup_lt_is_Some. apply lookup_lt_Some in H1. lia. }
      iDestruct "H" as (???) "(EQ & Pown & BIG)". repeat iExists _. iFrame "EQ Pown".
      iApply (big_sepL_impl with "BIG"). iModIntro. iIntros (???) "SB".
      iApply (ShadowedBy_trans with "SB el4←li4r"). }

  (* Create `OmoHb` resources *)
  iAssert (@{V4} OmoSeenEventS γr γgn γpn1 (length El4))%I with "[]" as "#⊒eln4@V4".
  { iSplit; [iExists (length El4); iSplit|].
    - iApply view_at_objective_iff. iApply (OmoEq_get_from_Einfo with "eln4✓eVln4").
    - iApply (OmoEview_mono_obj with "⊒Mnp1'@V4"); set_solver-.
    - repeat iExists _. iFrame "eln4✓eVln4". rewrite eVln4EV. iSplit; [done|]. simpl. done. }
  iAssert (@{V4} OmoSeenEventS γr γgn γln2 0)%I with "[]" as "#⊒e0n2@V4".
  { iSplit; [iExists 0; iSplit|].
    - iApply view_at_objective_iff. iApply (OmoEq_get_from_Einfo with "e0n2✓eV0n2").
    - iFrame "⊒Mn2@V4".
    - repeat iExists _. iFrame "e0n2✓eV0n2". rewrite eV0n2EV. iSplit; [done|]. simpl. done. }
  iDestruct (view_at_mono_2 _ V4 with "⊒pn1p@Vkpn1") as "⊒pn1p@V4"; [solve_lat|].

  iMod (OmoHbSingletonS_new with "Mkeyv● opId✓eVop ⊒eln4@V4") as "[Mkeyv● #opId⊒eln4]"; [done|].
  iMod (OmoHbSingletonS_new with "Mkeyv● opId✓eVop ⊒e0n2@V4") as "[Mkeyv● #opId⊒e0n2]"; [done|].
  iMod (EdgeSetInvHb_new with "Mkeyv● opId✓eVop EInvli4l") as "[Mkeyv● #EInvHBli4l]"; [done|].
  iMod (EdgeSetInvHb_new with "Mkeyv● opId✓eVop EInvli4r") as "[Mkeyv● #EInvHBli4r]"; [done|].
  iMod (OldestPathHb_new with "Mkeyv● opId✓eVop ⊒pn1p@V4") as "[Mkeyv● #opId⊒pn1p]"; [done|].
  iDestruct (OmoHbToken_finish with "Mkeyv●") as "[Mkeyv● Mkeyv●']".

  (* Prepare to close the invariant *)
  iAssert (∃ st, LinkTrackedByOMO γkn γpn1 (length El4) keyvpn1 genkpn1 st)%I
    with "[-]" as (stpn1) "#LTBOeln4".
  { iDestruct (big_sepL_lookup _ _ 0 with "BIG_LLILG1") as (?) "[LLILG %HGL]".
    { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia]. done. }
    rewrite (_: ((0 + 0)%nat + keyvpn1 = keyvpn1)%Z); [|lia].
    rewrite decide_True in HGL; [|lia]. destruct HGL as [CONDlenGL CONDlastGL].
    have [st Hst] : is_Some (last GL.*2).
    { rewrite fmap_last fmap_is_Some last_is_Some. unfold not. intros. subst GL.
      simpl in CONDlenGL. lia. }
    iDestruct (LastLInkInLastGen_LinkTrackedByOMO with "LLILG") as "#LTBO"; [done|].

    destruct (decide (length GL = genkpn1 + 1)) as [EQlenGLgenkpn1|NEQlenGLgenkpn1].
    - have EQ : genkpn1 = length GL - 1 by lia. subst genkpn1.
      iExists _. iFrame "LTBO".
    - have EQ : genkpn1 = length GL - 2 by lia. subst genkpn1.
      have [γgl' [Vst LASTGL]] : ∃ γgl' Vst, last GL = Some (γgl', (false, Vst)).
      { have [x LASTGL] : is_Some (last GL) by rewrite last_is_Some; destruct GL.
        destruct x as [γgl' st'].
        have [Vst LASTGL'] : ∃ Vst, last GL.*2 = Some (false, Vst) by apply CONDlastGL; lia.
        rewrite fmap_last LASTGL in LASTGL'. inversion LASTGL'. subst st'. clear LASTGL'.
        do 2 eexists. done. }
      rewrite fmap_last LASTGL in Hst. inversion Hst. subst st. clear Hst.
      rewrite last_lookup' in LASTGL.

      iAssert (⌜ ∃ Vst', GL !! (length GL - 2) = Some (γgl', (true, Vst')) ⌝)%I with "[-]" as %[Vst' pLASTGL].
      { have keyvpn1kN4 : keyvpn1 ∈ dom kN4 by apply VALdom4; lia.
        rewrite elem_of_dom in keyvpn1kN4. destruct keyvpn1kN4 as [x HkN4keyvpn1].
        iDestruct (big_sepM_lookup _ _ keyvpn1 with "HkN4") as "H".
        { rewrite lookup_delete_ne; [|lia]. done. }
        iDestruct "H" as (γk γks E omo γkg GL') "([-> %EQlenGL] & #GNγk & #keyvpn1↪γ & M● & GL● & SBGL & HBLomo)".

        iAssert (⌜ GL' = GL ⌝)%I with "[-]" as %->.
        { iDestruct "LLILG" as (??????) "(keyvpn1↪γ' & GNγk' & GL●' & _)".
          iDestruct (ghost_map_elem_agree with "keyvpn1↪γ keyvpn1↪γ'") as %[<- <-]%pair_inj. iClear "keyvpn1↪γ'".
          iDestruct (OmoGname_agree with "GNγk GNγk'") as %<-. iClear "GNγk'".
          iDestruct (mono_list_auth_own_agree with "GL● GL●'") as %[_ ->]. done. }

        iDestruct (big_sepL_lookup with "SBGL") as "H"; [exact LASTGL|].
        iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st. clear EQ.
        iEval (rewrite decide_True; [|split; [done|lia]]) in "Cond".
        iDestruct "Cond" as (?) "#IDX".
        iDestruct (mono_list_auth_idx_lookup with "GL● IDX") as %Hlookup.
        rewrite (_: length GL - 1 - 1 = length GL - 2) in Hlookup; [|lia].
        iPureIntro. eexists. done. }

      iDestruct "LLILG" as (????? links) "(keyvpn1↪γ & GNγk & GL● & %LASTGL' & _)".
      rewrite last_lookup' LASTGL in LASTGL'. inversion LASTGL'. subst γgl0 st. clear LASTGL'.
      iDestruct "LTBO" as (??? γgl'' links' i) "(keyvpn1↪γ' & GNγk' & IDX & links'◯ & %Hi)".
      iDestruct (ghost_map_elem_agree with "keyvpn1↪γ keyvpn1↪γ'") as %[<- <-]%pair_inj. iClear "keyvpn1↪γ'".
      iDestruct (OmoGname_agree with "GNγk GNγk'") as %<-. iClear "GNγk'".
      iDestruct (mono_list_auth_idx_lookup with "GL● IDX") as %Hlookup.
      rewrite LASTGL in Hlookup. inversion Hlookup. subst γgl''. clear Hlookup.

      repeat iExists _. iFrame "keyvpn1↪γ GNγk links'◯".
      iDestruct (mono_list_lb_own_get with "GL●") as "#GL◯".
      iDestruct (mono_list_idx_own_get with "GL◯") as "$"; [done|].
      iPureIntro. done. }

  iAssert (LinkTrackedByOMO γkn γln2 0 keyv (length GL4) (true, V4))%I with "[-]" as "#LTBOe0n2".
  { iDestruct (mono_list_idx_own_get (length GL4) with "GL4'◯") as "IDXGL".
    { rewrite lookup_app_1_eq. done. }
    do 5 iExists _. iExists 0. iFrame "keyv↪γ GNγkeyv IDXGL Hγkg4◯". done. }

  iDestruct ("BIGGlvlpn1" with "[Ml4● omol4↦ Hγwpn1●' pn1↪γp]") as "BIGGlvlpn1".
  { repeat iExists _. rewrite shift_0. iFrame "Ml4● omol4↦ Hγwpn1●'".
    rewrite Homol4 omo_append_w_write_op (@decide_True _ (keyvpn1 ≠ ub)); [|lia]. iSplitR.
    - iApply big_sepL_snoc. iFrame "Linkl4".
      repeat iExists _. iFrame "eln4✓eVln4". rewrite eVln4EV. iSplit.
      { iPureIntro. split; [done|]. by left. }
      iFrame "EInvli4l ⊒eln4@V4". iSplitR; last iSplit; last iSplit; last iSplit;
      last iSplit; last iSplit; last iSplit.
      + have NZomol4 : length omol4 ≠ 0 by destruct omol4.
        rewrite -omo_write_op_length {1}(_: length omol4 = S (length omol4 - 1)); [|lia].
        repeat iExists _. iFrame "Ml4◯ el4✓eVl4". iPureIntro. rewrite eVl4EV. done.
      + repeat iExists _. iFrame "HMnode2".
      + repeat iExists _. iFrame "Tnode2".
      + iPureIntro. split_and!; try done; lia.
      + iPureIntro. lia.
      + iExists _. iFrame "Tnode2 eln4↦ₗγln2".
      + iDestruct "LTBOel4" as (V) "[LTBOel4 %LeVVl4]".
        iDestruct (LinkTrackedByOMO_agree with "LTBOeln4 LTBOel4") as %->.
        iExists _. iFrame "LTBOeln4". iPureIntro. solve_lat.
      + iApply (big_sepL_impl with "LTBO1"). iModIntro. iIntros (???) "H".
        iDestruct "H" as (??) "[H %]". repeat iExists _. iFrame "H". iPureIntro. solve_lat.
    - repeat iExists _. iFrame "eln4✓eVln4". rewrite last_snoc eVln4EV. iSplit; [done|].
      simpl. iFrame "pn1↪γp". }

  iDestruct (big_sepS_delete_2 with "[Res BIGGlvlpn1 NMI] Hnodes4") as "Hnodes4".
  { repeat iExists _. iFrame "Tpn1 HMpn1 Res BIGGlvlpn1 NMI".
    iPureIntro. split_and!; try done; try lia. rewrite !list_lookup_fmap HGlvlpn10. done. }

  iAssert (NodesInv γkn γr γp γgn ({[γln2]} ∪ nodes4) lb ub l ML)%I
    with "[Hnodes4 BIG1Glvl2 node2↦@V3 node2₁↦@V3 node2₂↦@V3 node2↪γp Mm2● omom2↦ Hγmw2●]" as "Hnodes4".
  { iApply big_sepS_insert; [done|]. iFrame "Hnodes4".
    repeat iExists _. iFrame "Tnode2 HMnode2".
    iSplit; last iSplitL "node2↦@V3 node2₁↦@V3 node2₂↦@V3"; last iSplitL "Mm2● omom2↦ Hγmw2●".
    - iAssert (⌜ keyv = lb ↔ node2 = l ⌝)%I with "[-]" as %Equiv.
      { have NEQkeyvlb : keyv ≠ lb by lia.
        destruct (decide (node2 = l)) as [->|NEQnode2l]; [|iPureIntro; done].
        iDestruct (NodeTracked'_agree_2 with "Tγh Tnode2") as %<-.
        exfalso. apply NINγln2. done. }

      iPureIntro. split_and!; try lia.
      + rewrite !list_lookup_fmap H0Glvl2. done.
      + rewrite decide_False; [done|lia].
      + done.
    - iSplitR; last iSplitR; last iSplitR.
      + iExists _. iFrame "OPnode2". iApply big_sepL_snoc_obj. iFrame "⊒pn1p@V4 ⊒eln4@V4 EInvli4l".
      + repeat iExists _. iFrame "HMnode2₃ ⊒Mm2@V4".
      + iDestruct (view_at_objective_iff _ V4 with "BIG2Glvl2") as "Res".
        iAssert (@{V4} ⊒V4)%I with "[]" as "⊒V4@V4"; [done|].
        iCombine "Res ⊒V4@V4" as "Res'". iApply (view_at_mono with "Res'"); [done|].

        iIntros "[#BIG #⊒V4]".
        iApply (big_sepL_impl with "BIG"). iModIntro. iIntros (???) "H".
        iDestruct "H" as (??) "(_ & _ & _ & #Seen)".
        iDestruct (view_at_elim with "⊒V4 Seen") as "Seen'". iFrame "Seen'".
      + iExists 1%Qp. rewrite LENGlvl2 Nat.add_sub. iFrame.
    - repeat iExists _. iFrame "HMnode2₃ Mm2● omom2↦ Hγmw2●". simpl.
      iSplitR; [iPureIntro; lia|]. iSplitL; [|done].
      repeat iExists _. iFrame "em2✓eVm2". iSplitR; [iPureIntro; rewrite eVm2EV; done|].
      iEval (rewrite bool_decide_true; [|lia]).
      iEval (rewrite decide_True; [|lia]). repeat iExists _. iFrame "LTBOe0n2".
      iPureIntro. solve_lat.
    - iAssert ([∗ list] gen↦glvl ∈ Glvl2,
        match gen with
        | 0 => ⎡node2 ↪[γp] 0⎤
        | S _ => emp
        end)%I with "[node2↪γp]" as "BIGγp".
      { destruct Glvl2; [done|]. simpl. iFrame "node2↪γp". done. }

      iCombine "BIG1Glvl2 BIGγp" as "BIG". rewrite -big_sepL_sep.
      iApply (big_sepL_impl with "BIG"). iModIntro.
      iIntros (i glvl Hglvl) "[H node2↪γp]".
      iDestruct "H" as (eVl0 svl2) "(%Hsvl2 & M● & omo↦ & Hγw●)".
      iAssert (⎡mono_list_auth_own glvl.2 (1/2)%Qp [0]⎤ ∗
        match i with
        | 0 => emp
        | S _ => ⎡mono_list_auth_own glvl.2 (1/2)%Qp [0]⎤
        end)%I with "[Hγw●]" as "[Hγw● Hi]".
      { destruct i; [iFrame|].
        iDestruct "Hγw●" as "[H1 H2]". iFrame. }

      repeat iExists _. iFrame "M● omo↦ Hγw●". iSplitR.
      + rewrite (@decide_True _ (keyv ≠ ub)); [|lia]. iApply big_sepL_singleton. clear eVl0.
        iDestruct (big_sepL_lookup with "BIG2Glvl2") as "H"; [exact Hglvl|].
        iDestruct "H" as (eVl0 svl3) "(%Hsvl3 & el0✓eVl0 & %eVl0EV & #⊒Ml0@V4)".
        rewrite Hsvl2 in Hsvl3. inversion Hsvl3. subst svl3. clear Hsvl3.

        destruct i.
        * inversion Hsvl2. subst svl2. clear Hsvl2.
          rewrite H0Glvl2 in Hglvl. inversion Hglvl. subst glvl. clear Hglvl.
          repeat iExists _. iFrame "el0✓eVl0 LTBO2 EInvli4r". rewrite eVl0EV.
          iSplit. { iPureIntro. split; [done|]. by left. }
          iSplit; [done|]. iSplit; [done|]. iSplit.
          { repeat iExists _. iFrame "HMsn1". }
          iSplit. { iExists _. iFrame "Tsn1". }
          iSplit. { iPureIntro. split_and!; [done|solve_lat|]. lia. }
          iSplit. { iPureIntro. lia. } simpl. iSplit; last iSplit.
          -- iSplit.
             ++ iExists 0. iFrame "⊒Ml0@V4". iApply view_at_objective_iff.
                iApply (OmoEq_get_from_Einfo with "el0✓eVl0").
             ++ repeat iExists _. iFrame "el0✓eVl0". rewrite eVl0EV. iSplit; [done|].
                simpl. done.
          -- iExists _. iFrame "Tsn1 li4r↦ₗsn1".
          -- iExists _. rewrite (@bool_decide_true (keyv ≠ lb)); [|lia]. iFrame "LTBOe0n2". iPureIntro. solve_lat.
        * simpl in Hsvl2. iDestruct (big_sepL_lookup with "BIGsvl1") as "H"; [exact Hsvl2|].
          iDestruct "H" as (??????) "((-> & %LEkeyvkeyv' & %HSi & %LeVk'V1 & _) & #HMnode' & #Tnode' & _)".

          repeat iExists _. iFrame "el0✓eVl0 Tnode'". rewrite eVl0EV. iSplit.
          { iPureIntro. split; [done|]. by left. }
          iSplit. { done. }
          iSplit. { iExists _. iFrame "HMnode'". }
          iPureIntro. split_and!; try done; [|solve_lat].
          apply lookup_lt_Some in HSi. rewrite !fmap_length in HSi. done.
      + destruct i; [|iFrame]. clear eVl0.
        iDestruct (big_sepL_lookup with "BIG2Glvl2") as "H"; [exact Hglvl|].
        iDestruct "H" as (eVl0 svl3) "(%Hsvl3 & el0✓eVl0 & %eVl0EV & #⊒Ml0@V4)".
        inversion Hsvl3. subst svl3. clear Hsvl3.
        repeat iExists _. iFrame "el0✓eVl0". rewrite eVl0EV. iSplit; [done|].
        simpl. iFrame "node2↪γp". }

  iAssert (LatestPath γkn γr γp γgn (take idxpn1 LP4 ++ pn1 :: node2 :: drop (S idxpn1) LP4))%I
    with "[HLP4l HLP4r Hγkg4' GL4●' Hγwpn1● PBnode2 PBnode4 BIG_LLILG1 BIG_LLILG2 Hγwn2●]" as "HLP4".
  { iApply big_sepL_app. iSplitL "HLP4l"; [|iSplitL "PBnode2 BIG_LLILG1 Hγwpn1●"; [|iSplitR "HLP4r"]].
    - iApply (big_sepL_impl with "HLP4l"). iModIntro. iIntros (i x Hx) "H".
      iIntros (node' Hnode'). iApply "H". iPureIntro.
      apply lookup_lt_Some in Hx as LTi.
      destruct (decide (i = length (take idxpn1 LP4) - 1)) as [->|NEQi].
      + rewrite Nat.sub_add in Hnode'; [|lia].
        rewrite lookup_app_r in Hnode'; [|lia].
        rewrite (_: length (take idxpn1 LP4) - length (take idxpn1 LP4) = 0) in Hnode'; [|lia].
        inversion Hnode'. subst node'. clear Hnode'.
        rewrite Nat.sub_add; [|lia]. rewrite lookup_app_r; [|lia].
        rewrite (_: length (take idxpn1 LP4) - length (take idxpn1 LP4) = 0); [|lia].
        simpl. done.
      + rewrite lookup_app_l in Hnode'; [|lia].
        rewrite lookup_app_l; [|lia]. done.
    - iIntros (node' Hnode'). rewrite lookup_app_r in Hnode'; [|lia].
      rewrite (_: length (take idxpn1 LP4) + 0 + 1 - length (take idxpn1 LP4) = 1) in Hnode'; [|lia].
      inversion Hnode'. subst node'. clear Hnode'.

      repeat iExists _. iFrame "Tpn1 Tnode2 eln4✓eVln4 PBnode2 Hγwpn1●".
      rewrite eVln4EV. iSplit; [done|]. simpl. iSplit; [done|].
      iSplit. { iPureIntro. rewrite Homol4 omo_append_w_write_op last_snoc. done. }
      iSplit. { done. } iSplit.
      { repeat iExists _. iFrame "HMpn1".
        iPureIntro. rewrite list_lookup_fmap HGlvlpn10. done. }
      iSplit. { repeat iExists _. iFrame "HMnode2". }
      iSplit. { done. }
      iApply (big_sepL_impl with "BIG_LLILG1"). iModIntro.
      iIntros (???) "H". iDestruct "H" as (?) "[H %Pure]".
      iExists _. iFrame "H". iPureIntro. destruct (decide (x = keyvpn1)); [done|].
      des. exists V. split; [done|]. solve_lat.
    - iIntros (node' Hnode'). rewrite lookup_app_r in Hnode'; [|lia].
      rewrite (_: length (take idxpn1 LP4) + 1 + 1 - length (take idxpn1 LP4) = 2) in Hnode'; [|lia].
      rewrite /= lookup_drop (_: S idxpn1 + 0 = idxpn1 + 1) in Hnode'; [|lia].
      rewrite Hnode4 in Hnode'. inversion Hnode'. subst node'. clear Hnode'.

      repeat iExists _. iFrame "Tnode2 Tsn1 e0n2✓eV0n2 Hγwn2● PBnode4".
      rewrite eV0n2EV. iSplit; [done|]. simpl. iSplit; [done|]. iSplit; [done|].
      iSplit. { rewrite last_snoc. done. } iSplit.
      { repeat iExists _. iFrame "HMnode2".
        iPureIntro. rewrite list_lookup_fmap H0Glvl2. done. }
      iSplit. { repeat iExists _. iFrame "HMsn1". } iSplit. { done. }

      rewrite (_: Zseq keyv (keyvsn1 - 1) = keyv :: Zseq (keyv + 1) (keyvsn1 - 1)); last first.
      { rewrite (Zseq_split keyv keyv (keyvsn1 - 1)); [|lia..].
        rewrite {1}/Zseq (_: Z.to_nat (keyv - keyv + 1) = 1); [|lia]. simpl.
        rewrite (_: (0%nat + keyv = keyv)%Z); [|lia]. done. }
      iSplitR "BIG_LLILG2".
      + iExists GL4'. iSplitL; last first.
        { iPureIntro. rewrite decide_True; [|lia]. rewrite app_length /=. lia. }

        repeat iExists _. iFrame "keyv↪γ GNγkeyv GL4●' Hγkg4'".
        iPureIntro. rewrite last_snoc. split_and!; try done.
        rewrite bool_decide_true; [|lia]. rewrite Forall_singleton. done.
      + iApply (big_sepL_impl with "BIG_LLILG2"). iModIntro. iIntros (i x Hx) "H".
        iDestruct "H" as (?) "[H %Pure]". iExists _. iFrame "H". iPureIntro.
        apply lookup_Zseq_Some in Hx as Hi.
        rewrite decide_False; [|lia]. rewrite decide_False in Pure; [|lia].
        des. exists V. split; [done|]. solve_lat.
    - iApply (big_sepL_impl with "HLP4r"). iModIntro. iIntros (i x Hx) "H".
      iIntros (node' Hnode'). iApply "H". iPureIntro.
      apply lookup_lt_Some in Hx as LTi. rewrite drop_length in LTi.
      rewrite lookup_app_r in Hnode'; [|lia].
      rewrite (_: length (take idxpn1 LP4) + S (S i) + 1 - length (take idxpn1 LP4)
        = S (S (S i))) in Hnode'; [|lia].
      simpl in Hnode'.

      rewrite lookup_app_r; [|lia].
      rewrite (_: length (take idxpn1 LP4) + S i + 1 - length (take idxpn1 LP4) = S (S i)); [|lia].
      simpl. done. }

  iDestruct (OmoUB_singleton with "opId✓eVop") as "#UB".
  iDestruct (OmoUB_into_gen _ _ _ _ _ _ _ _ (wr_event (length omok4)) with "Mkeyv● UB") as %UBopId.
  { rewrite lookup_omo_wr_event omo_append_w_write_op omo_write_op_length lookup_app_1_eq. done. }
  iDestruct (OmoSnapOmo_get with "Mkeyv●") as "#Mkeyv◯".
  iAssert (PerKeyOmoInv γkn γr γgn kN4 lb)%I with "[HkN4 GL4● Hγkg4 SBGL4 HBLomok4 Mkeyv●]" as "HkN4".
  { rewrite -{2}(insert_delete kN4 keyv (γkeyv,γskeyv)); [|done].
    iApply big_sepM_insert; [by rewrite lookup_delete|]. iFrame "HkN4".
    subst GL4' stlistk4'. repeat iExists _. iFrame "keyv↪γ GNγkeyv GL4●".
    rewrite fmap_app /=. iFrame "Mkeyv●". iSplitR.
    { iPureIntro. split; [done|].
      rewrite omo_append_w_length app_length /=. lia. }

    iSplitL "Hγkg4 SBGL4".
    - iApply big_sepL_snoc. iFrame "SBGL4".
      repeat iExists _. iSplitR; [done|]. iSimpl.
      iExists _. iFrame "Hγkg4". iApply big_sepL_singleton. iFrame "SBli4r".
      repeat iExists _. iFrame "Tnode2". iSplitR; [repeat iExists _; iFrame "HMnode2"|].
      iEval (rewrite decide_True; [|lia]). iIntros (j Hj). lia.
    - iApply (HbLinks_append_w with "HBLomok4 []").
      rewrite /HbLinksInner.
      do 3 iExists _. iExists 0,_.
      iDestruct (mono_list_idx_own_get 0 with "Hγkg4◯") as "$"; [done|].
      iDestruct (mono_list_idx_own_get with "GL4'◯") as "$".
      { rewrite EQlenGL4 lookup_app_1_eq. done. }
      iFrame "OPnode2". iSplitL; last iSplitL; last iSplitL.
      + repeat iExists _. iFrame "Tnode2 e0n2✓eV0n2". iSplit; last iSplit.
        * repeat iExists _. iFrame "HMnode2".
        * repeat iExists _. iFrame "HMsn1".
        * iPureIntro. rewrite eV0n2EV. done.
      + repeat iExists _. iFrame "Tnode2". iSplitR; [repeat iExists _; iFrame "HMnode2"|]. done.
      + iFrame "opId⊒e0n2 EInvHBli4r".
      + iApply big_sepL_snoc. iFrame "opId⊒pn1p opId⊒eln4 EInvHBli4l". }

  (* Do an actual commit *)
  iMod ("Commit" $! true with "[$⊒V4 Mkeyv●' WCOMMIT]") as "HΦ".
  { iSplitL "Mkeyv●'"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
    - repeat iExists _. iFrame "keyv↪γ Hγg SInv Tγh Iγh HMl ⊒Mh0 ⊒Vkl".
      iDestruct (view_at_elim with "⊒V4 ⊒M'@V4") as "$". done.
    - iPureIntro. clear -LeV0Vk1V1 LeV1V3 LeV3V4. solve_lat. }

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγp4 Hγr4 Hγgn4 Hγkn4 Hnodes4 HLP4 HkN4]") as "_".
  { rewrite -gset_to_gmap_union_singleton.
    repeat iExists _. iFrame "Hγg Hγr4 Hγgn4 Hγkn4 Hnodes4 HLP4 HkN4 Hγp4".
    iSplitL; last iSplit.
    - iDestruct "HLnode4" as (????) "[HMLnode %LAST]".
      have [Lnode' HLnode'] : is_Some (last (drop (S idxpn1) LP4)).
      { rewrite last_is_Some. unfold not. intros.
        apply (f_equal length) in H. rewrite drop_length /= in H.
        apply lookup_lt_Some in Hnode4. lia. }
      rewrite last_app last_cons HLnode' /= in LAST. inversion LAST. subst Lnode'. clear LAST.

      repeat iExists _. iFrame "HMLnode". iPureIntro.
      rewrite last_app !last_cons HLnode'. done.
    - iApply big_sepM_insert; [by rewrite -not_elem_of_dom|].
      iFrame "TNG4 Tnode2".
    - iPureIntro. split_and!; try done.
      + rewrite /LP_valid. intros. have [EQnode|INnode] : node = node2 ∨ node ∈ LPN4 by set_solver +H.
        * subst node. set_solver-.
        * apply VALLP4 in INnode.
          rewrite -(take_drop idxpn1 LP4) (drop_S _ pn1) in INnode; [|done].
          set_solver +INnode.
      + rewrite dom_insert_L. set_solver +SubLPN4NG4.
      + destruct (decide (idxpn1 = 0)) as [->|NEQidxpn1].
        * rewrite take_0 /=. rewrite LPl4 in Hidxpn1. done.
        * rewrite lookup_app_l; [|by rewrite take_length;lia].
          rewrite lookup_take_Some. split; [|lia]. done. }

  (* Now perform insertion on upper levels *)
  iModIntro. wp_if. iClear "pn1₁↦".
  have [lvl [EQlvl LeLvl]] : ∃ (lvl : nat), lvl = 1 ∧ lvl ≤ TL + 1 by exists 1; lia.
  have NEQlvl : lvl ≠ 0 by lia.
  rewrite {3}(_: LitInt 1 = LitInt lvl); [|by subst lvl]. clear EQlvl.

  (* Cleanup context for speedup *)
  iAssert (SL ↦ #sn1 ∗
    ([∗ list] n↦pv' ∈ (#pn1 :: pvl1), ∃ node' keyv' (Vk' : view) Glvl' γl',
      ⌜pv' = #node' ∧ (keyv' < keyv)%Z ∧ Glvl'.*1.*1 !! n = Some γl' ∧ Vk' ⊑ V1⌝ ∗
      (∃ (genk' : nat) (nxt' : loc), meta node' nroot (genk', keyv', Vk', Glvl', nxt')) ∗
      (∃ γl, NodeTracked' γr γgn γl node') ∗ @{V1} OmoEview γl' {[0]}) ∗
    ([∗ list] n↦sv' ∈ (#sn1 :: svl1), ∃ node' keyv' Glvl' γl' (genk' : nat) (Vk' : view),
      ⌜sv' = #node'
      ∧ (keyv ≤ keyv')%Z ∧ Glvl'.*1.*1 !! n = Some γl' ∧ Vk' ⊑ V1 ∧ True⌝ ∗
      (∃ nxt' : loc, meta node' nroot (genk', keyv', Vk', Glvl', nxt')) ∗
      (∃ γl, NodeTracked' γr γgn γl node') ∗ @{V1} OmoEview γl' {[0]}) ∗
    meta node2 nroot (length GL4, keyv, V4, Glvl2, nxt2) ∗
    NodeTracked' γr γgn γln2 node2 ∗ ⊒V4 ∗ InternInv N γg l ∗
    SeenKey N γg l keyv M ∗ ⎡keyv ↪[γkn]□ (γkeyv, γskeyv)⎤ ∗
    ⎡own γg (to_agree (γkn, γr, γp, γgn, lb, ub, ML))⎤)%I
      with "[SL↦]" as "(SL↦ & BIGpvl1' & BIGsvl1' & HMnode2' &
        Tnode2' & ⊒V4' & SInv' & SeenKey' & keyv↪γ' & Hγg')".
  { simpl. iFrame "SL↦ BIGpvl1 BIGsvl1 HMnode2 Tnode2 ⊒V4 keyv↪γ Hγg SInv". iSplit; last iSplit.
    - repeat iExists _. iFrame "⊒Mpn1@V1". iSplit; last iSplit; last first.
      + repeat iExists _. iFrame "Tpn1".
      + repeat iExists _. iFrame "HMpn1".
      + iPureIntro. split_and!; try done.
        rewrite !list_lookup_fmap HGlvlpn10. done.
    - repeat iExists _. iFrame "⊒Msn1@V1". iSplit; last iSplit; last first.
      + repeat iExists _. iFrame "Tsn1".
      + repeat iExists _. iFrame "HMsn1".
      + iPureIntro. split_and!; try done. lia.
    - repeat iExists _. iFrame "keyv↪γ Hγg Tγh Iγh HMl ⊒Mh0 ⊒Vkl ⊒M". done. }
  iClear "#". clear svl. iDestruct "SInv'" as "#SInv".
  iDestruct "BIGpvl1'" as "#BIGpvl". iDestruct "BIGsvl1'" as "#BIGsvl".
  iDestruct "HMnode2'" as "#HMnode2". iDestruct "Tnode2'" as "#Tnode2".
  iDestruct "⊒V4'" as "#⊒V4". iDestruct "SeenKey'" as "#SeenKey".
  iDestruct "keyv↪γ'" as "#keyv↪γ". iDestruct "Hγg'" as "#Hγg".

  iCombine "PL↦ PL₁↦" as "PL↦". rewrite -own_loc_na_vec_cons.
  iCombine "SL↦ SL₁↦" as "SL↦". rewrite -own_loc_na_vec_cons.
  have [pvl [Hpvl LENpvl]] : ∃ pvl, pvl = #pn1 :: pvl1 ∧ length pvl = ML + 1 by eexists.
  have [svl [Hsvl LENsvl]] : ∃ svl, svl = #sn1 :: svl1 ∧ length svl = ML + 1 by eexists.
  rewrite -Hpvl -Hsvl. clear Hpvl Hsvl LENpvl0 LENsvl0 LENpvl1 LENsvl1.

  iAssert (∃ V, ⊒V ∧ ⌜ V1 ⊑ V ∧ V4 ⊑ V ⌝)%I with "[]" as (V) "[#⊒V [%LeV1V %LeV4V]]".
  { iExists V4. iFrame "⊒V4". iPureIntro. solve_lat. }
  clear LeV0Vk1V1 LeVkpn1V1 LeVksn1V1 LeV1V3.

  iLöb as "IH" forall (lvl pvl svl V1 V LENpvl LENsvl LeLvl NEQlvl LeV1V LeV4V) "BIGsvl BIGpvl ⊒V".
  wp_pures. destruct (le_lt_dec lvl TL) as [LElvlTL|LTTLlvl]; last first.
  { (* Finished iteration *)
    have EQlvl : lvl = TL + 1 by lia. subst lvl.
    rewrite bool_decide_true; [|lia].
    wp_seq. wp_let. wp_op.

    wp_apply (wp_delete with "[$PL↦ †PL]"); [solve_ndisj|simpl in *;lia|..].
    { iLeft. rewrite LENpvl (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
    iIntros "_". wp_seq. wp_op.
    wp_apply (wp_delete with "[$SL↦ †SL]"); [solve_ndisj|simpl in *;lia|..].
    { iLeft. rewrite LENsvl (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
    iIntros "_". wp_pures. by iApply "HΦ". }

  rewrite bool_decide_false; [|lia].
  wp_pures. rewrite (_: Z.to_nat (Z.of_nat lvl) = lvl); [|lia].

  have [pv Hpv] : is_Some (pvl !! lvl). { rewrite lookup_lt_is_Some. lia. }
  have [sv Hsv] : is_Some (svl !! lvl). { rewrite lookup_lt_is_Some. lia. }
  iDestruct (big_sepL_lookup with "BIGpvl") as "H"; [exact Hpv|].
  iDestruct "H" as (pn keyvpn Vkpn Glvlpn γlpn) "((-> & %LTkeyvpnkeyv & %HGlvlpn & %LeVkpnV1) &
    HMpn & Tpn & ⊒Mpn@V1)".
  iDestruct (big_sepL_lookup with "BIGsvl") as "H"; [exact Hsv|].
  iDestruct "H" as (sn keyvsn Glvlsn γlsn genksn Vksn) "((-> & %Lekeyvkeyvsn & %HGlvlsn &
    %LeVksnV1 & _) & HMsn & Tsn & ⊒Msn@V1)".

  rewrite -{2}(take_drop lvl pvl) -{2}(take_drop lvl svl) !own_loc_na_vec_app.
  iDestruct "PL↦" as "[PL↦l PL↦r]". iDestruct "SL↦" as "[SL↦l SL↦r]".
  rewrite take_length Nat.min_l; [|lia].
  rewrite (drop_S pvl #pn); [|done].
  rewrite own_loc_na_vec_cons. iDestruct "PL↦r" as "[PL↦ PL↦r]".
  rewrite take_length Nat.min_l; [|lia].
  rewrite (drop_S svl #sn); [|done].
  rewrite own_loc_na_vec_cons. iDestruct "SL↦r" as "[SL↦ SL↦r]".

  wp_read. wp_pures. rewrite (_: Z.to_nat (Z.of_nat lvl) = lvl); [|lia].
  wp_read. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (! _)%E.

  (* Inv access to get non-atomic points-to resources *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn5 γr5 γp5 γgn5 lb5 ub5 ML5 kN5) "(%nodes5 & %LP5 & %LPN5 & %NG5 & Hγg' & Hγr5 & Hγkn5 & Hγp5 & Hγgn5 &
    HkN5 & Hnodes5 & HLP5 & HLnode5 & #TNG5 & (%VALdom5 & %VALLP5 & %SubLPN5NG5 & %LPl5 & %LTlb5ub5))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn5 γr5 γp5 γgn5 lb5 ub5 ML5. clear EQgname. iClear "Hγg'".

  iDestruct "Tpn" as (γlpn') "Tpn".
  iDestruct "HMpn" as (genkpn nxtpn) "HMpn".
  iDestruct (ReachableInv_NodeTracked' with "Hγr5 Tpn") as %γlpnnodes5.
  iDestruct (big_sepS_elem_of_acc with "Hnodes5") as "[H Hnodes5]"; [exact γlpnnodes5|].
  iDestruct "H" as (??????) "(T & HM & (%Hγlpn' & %LeLENGlvlpn & %EQLenGlvlpn &
    %VALkeyvpn & %CONDkeyvpnlb) & Res & NMI & BIGGlvlpn)".
  iDestruct (NodeTracked'_agree_1 with "Tpn T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMpn HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  iDestruct (NodeResource_dup with "Res") as "[Res Res']".
  iDestruct (view_at_mono_2 _ V with "Res'") as "Res'"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V Res'") as "(_ & _ & _ & (%q5 & _ & pn₁↦ & _))".
  wp_read.

  (* Close the invariant *)
  iDestruct ("Hnodes5" with "[BIGGlvlpn Res NMI]") as "Hnodes5".
  { repeat iExists _. iFrame "Tpn HMpn Res BIGGlvlpn NMI". iPureIntro. done. }
  iMod ("Hclose" with "[Hγr5 Hγkn5 Hγp5 Hγgn5 HkN5 HLP5 HLnode5 Hnodes5]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  iAssert (PL ↦∗ pvl)%I with "[PL↦l PL↦ PL↦r]" as "PL↦".
  { iCombine "PL↦ PL↦r" as "PL↦r".
    rewrite -own_loc_na_vec_cons -drop_S; [|done].
    iCombine "PL↦l PL↦r" as "PL↦".
    rewrite {2}(_: lvl = length (take lvl pvl)); [|by rewrite take_length; lia].
    rewrite -own_loc_na_vec_app take_drop. iFrame "PL↦". }
  iAssert (SL ↦∗ svl)%I with "[SL↦l SL↦ SL↦r]" as "SL↦".
  { iCombine "SL↦ SL↦r" as "SL↦r".
    rewrite -own_loc_na_vec_cons -drop_S; [|done].
    iCombine "SL↦l SL↦r" as "SL↦".
    rewrite {2}(_: lvl = length (take lvl svl)); [|by rewrite take_length; lia].
    rewrite -own_loc_na_vec_app take_drop. iFrame "SL↦". }

  iModIntro. wp_pures. rewrite (_: Z.to_nat (Z.of_nat lvl) = lvl); [|lia]. wp_bind (casʳᵉˡ(_,_,_))%E.

  (* Inv access *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn6 γr6 γp6 γgn6 lb6 ub6 ML6 kN6) "(%nodes6 & %LP6 & %LPN6 & %NG6 & Hγg' & Hγr6 & Hγkn6 & Hγp6 & Hγgn6 &
    HkN6 & Hnodes6 & HLP6 & HLnode6 & #TNG6 & (%VALdom6 & %VALLP6 & %SubLPN6NG6 & %LPl6 & %LTlb6ub6))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn6 γr6 γp6 γgn6 lb6 ub6 ML6. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr6 Tpn") as %γlpnnodes6.
  iDestruct (big_sepS_elem_of_acc with "Hnodes6") as "[H Hnodes6]"; [exact γlpnnodes6|].
  iDestruct "H" as (??????) "(T & HM & _ & Res & NMI & BIGGlvlpn)".
  iDestruct (NodeTracked'_agree_1 with "Tpn T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMpn HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  have [[[x γslpn] γwpn] HGlvlpn'] : is_Some (Glvlpn !! lvl).
  { rewrite lookup_lt_is_Some. apply lookup_lt_Some in HGlvlpn.
    rewrite !fmap_length in HGlvlpn. lia. }
  rewrite !list_lookup_fmap HGlvlpn' in HGlvlpn. inversion HGlvlpn. subst x. clear HGlvlpn.
  iDestruct (big_sepL_lookup_acc with "BIGGlvlpn") as "[H BIGGlvlpn]"; [exact HGlvlpn'|]. simpl.
  iDestruct "H" as (El6 omol6 mol6 Vb6) "(Ml6● & omol6↦ & Hγwp● & #Linkl6 & Hlvl)".
  iDestruct (OmoSnapOmo_get with "Ml6●") as "#Ml6◯".

  iDestruct (view_at_mono_2 _ V with "⊒Mpn@V1") as "⊒Mpn@V"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V ⊒Mpn@V") as "⊒Mpn".

  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅ with "[$Ml6● $omol6↦ $⊒Mpn $⊒V]"); try done; [solve_ndisj|].
  iIntros (b6 el6 genl6 vl6 Vl6 V6 mol6' omol6' eVl6 eVln6)
    "(Pures' & _ & #el6✓eVl6 & #eln6✓eVln6 & Ml6● & #⊒V6 & #⊒Mpn'@V6 & omol6↦ & CASE)".
  iDestruct "Pures'" as %(Eqgenl6 & eVl6EV & LeVV6).
  iDestruct "CASE" as "[(Pures & _) | [Pures Vw6]]".
  - (* CAS failed. Retry this level *)
    iDestruct "Pures" as %(-> & NEqvl6 & -> & Homol6 & eVln6EV & eVln6SYNC).

    (* Close the invariant *)
    iDestruct ("BIGGlvlpn" with "[Ml6● omol6↦ Hγwp● Hlvl]") as "BIGGlvlpn".
    { repeat iExists _. iFrame "Ml6● omol6↦". rewrite Homol6 omo_insert_r_write_op.
      iFrame "Hγwp● Linkl6 Hlvl". }
    iDestruct ("Hnodes6" with "[Res BIGGlvlpn NMI]") as "Hnodes6".
    { repeat iExists _. iFrame "Tpn HMpn Res BIGGlvlpn NMI". iPureIntro. done. }
    iMod ("Hclose" with "[Hγr6 Hγkn6 Hγp6 Hγgn6 HkN6 HLP6 HLnode6 Hnodes6]") as "_".
    { repeat iExists _. iFrame "∗#%". done. }

    iModIntro. wp_if.
    wp_apply (queue_find_spec N with "⊒V6 SeenKey keyv↪γ Hγg [$PL↦ $SL↦]"); try done.

    iIntros (b7 V7 pvl7 svl7 gen7 lidx7 γkg7 γgl7 GL7 links7 p7 li7 Vk7) "H".
    iDestruct "H" as "(#⊒V7 & _ & PL↦ & SL↦ & _ & _ & _ & _ & _ & _ & _ & #BIGpvl7 & #BIGsvl7 &
      (%LENpvl7 & %LENsvl7 & %LeV6Vk7V7 & _))".

    wp_seq. iApply ("IH" $! lvl pvl7 svl7 V7 V7 with "[] [] [] [] [] [] †PL †SL [] †node2 †nxt2
      HΦ PL↦ SL↦ [] BIGpvl7 ⊒V7"); try done.
    + iPureIntro. solve_lat.
    + iModIntro. iApply (big_sepL_impl with "BIGsvl7"). iModIntro. iIntros (???) "H".
      iDestruct "H" as (??????) "(%Pures & H1 & H2 & H3)". des.
      repeat iExists _. iFrame "H1 H2 H3". iPureIntro. split_and!; try done.
  - (* CAS success. Go to the next level *)
    iDestruct "Pures" as %(-> & -> & ->).
    iDestruct "Vw6" as (Vw6 (Eqmol6 & Homol6 & eVln6EV & eVln6SYNC & LeVl6Vw6 & NEqVl6Vw6 & NLeV6Vl6 & NEqV6V6 & LeV6Vw6)) "_".

    (* Close the invariant *)
    rewrite {2}(_: lvl = S (lvl - 1)); [|lia].
    iCombine "Hγwp● Hlvl" as "Hγwp●".
    iMod (mono_list_auth_own_update (omo_write_op omol6') with "Hγwp●") as "[[Hγwp● Hγwp●'] _]".
    { rewrite Homol6 omo_append_w_write_op. by apply prefix_app_r. }
    iDestruct ("BIGGlvlpn" with "[Ml6● omol6↦ Hγwp● Hγwp●']") as "BIGGlvlpn".
    { repeat iExists _. iFrame "Ml6● omol6↦ Hγwp●". iSplitR; last first.
      { rewrite {2}(_: lvl = S (lvl - 1)); [|lia]. iFrame. }

      do 2 (rewrite decide_True; [|lia]). rewrite Homol6 omo_append_w_write_op.
      iApply big_sepL_snoc. iFrame "Linkl6". repeat iExists _. iFrame "eln6✓eVln6".
      rewrite eVln6EV. iSplit. { iPureIntro. split; [done|]. by left. }
      rewrite {14}(_: lvl = S (lvl - 1)); [|lia]. iSplit; last iSplit; last iSplit; last iSplit.
      - have NZomol6 : length omol6 ≠ 0 by destruct omol6.
        rewrite -omo_write_op_length {1}(_: length omol6 = S (length omol6 - 1)); [|lia].
        repeat iExists _. iFrame "Ml6◯ el6✓eVl6". iPureIntro. rewrite eVl6EV. done.
      - iEval (rewrite decide_False; [|lia]). done.
      - repeat iExists _. iFrame "HMnode2".
      - repeat iExists _. iFrame "Tnode2".
      - iPureIntro. split_and!; [lia|solve_lat|lia|done]. }
    iDestruct ("Hnodes6" with "[Res BIGGlvlpn NMI]") as "Hnodes6".
    { repeat iExists _. iFrame "Tpn HMpn Res BIGGlvlpn NMI". done. }
    iMod ("Hclose" with "[Hγr6 Hγkn6 Hγp6 Hγgn6 HkN6 HLP6 Hnodes6 HLnode6]") as "_".
    { repeat iExists _. iFrame "∗#%". done. }

    iModIntro. wp_if. wp_op. rewrite (_: (Z.of_nat lvl + 1 = Z.of_nat (lvl + 1))%Z); [|lia].
    iApply ("IH" $! (lvl + 1) pvl svl V1 V with "[] [] [] [] [] [] †PL †SL [] †node2 †nxt2
      HΦ PL↦ SL↦ BIGsvl BIGpvl ⊒V"); try done.
    + iPureIntro. lia.
    + iPureIntro. lia.
Qed.

End proof_queue_insert.
