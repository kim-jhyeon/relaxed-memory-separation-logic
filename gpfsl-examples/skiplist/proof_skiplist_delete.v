From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.skiplist Require Import code_skiplist spec_skiplist proof_skiplist_def_lemma.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc reachability.

Local Instance frame_exist_instantiate_disabled :
  FrameInstantiateExistDisabled := {}.

Section Skiplist_delete.
Context `{!noprolG Σ, !atomicG Σ, !skiplistG Σ}.

Local Notation iProp := (iProp Σ).
Local Notation vProp := (vProp Σ).

Implicit Types
  (γg γk γs γks γkn γr γl γls γkg γgl γp γw γa γgn : gname) (lb ub keyv : Z) (l node : loc) (nodes : gset gname)
  (kN : gmap Z (gname * gname)) (LP : list loc) (LPN : gset loc)
  (E : history skiplist_event) (Ed : history unit) (El : history loc_event) (eVl : omo_event loc_event)
  (GL : list (gname * per_key_state)) (OL : list ((Z * (gname * gname * (history skiplist_event) * omoT * list per_key_state)) * (gname * gname)))
  (NG : gmap loc gname) (Glvl : list (gname * gname * gname)) (ML TL : nat).

Local Open Scope nat_scope.

Lemma skiplist_delete_spec :
  skiplist_find_spec' →
  skiplist_delete_upper_level_spec' →
  skiplist_delete_spec' code_skiplist.skiplist_delete Key SeenKey MaxLevel.
Proof.
  intros skiplist_find_spec skiplist_delete_upper_level_spec.
  intros N DISJ l tid γg V0 M keyv ML0.
  iIntros "#⊒V0 #SeenKey #MaxLevel" (Φ) "AU".
  iDestruct "SeenKey" as (γkn γr γp γgn lb ub ML γkeyv γskeyv γh Vkl)
    "(Hγg & keyv↪γ & ⊒M & SInv & Tγh & Iγh & HMl & ⊒Mh0 & ⊒Vkl & %CONDkeyv)".

  iDestruct "MaxLevel" as (??????) "Hγg'".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".

  wp_lam. wp_pure _. wp_apply wp_new; [done|lia|done|].
  iIntros (PL) "([†PL|%] & PL↦ & _)"; [|lia].
  wp_let. wp_pure _. wp_apply wp_new; [done|lia|done|].
  iIntros (SL) "([†SL|%] & SL↦ & _)"; [|lia]. wp_let. wp_lam.

  (* Call `skiplist_find` *)
  wp_apply (skiplist_find_spec N with "⊒V0 [] keyv↪γ Hγg [$PL↦ $SL↦]"); try done. 1,2: lia.
  { repeat iExists _. iFrame "keyv↪γ". iFrame "#". done. } { iPureIntro. rewrite repeat_length. lia. }

  iIntros (b1 V1 pvl1 svl1 omok1 stlistk1 gen1 lidx1 γkg1 γgl1 GL1 links1 p1 li1 Vk1) "H".
  iDestruct "H" as "(#⊒V1 & #SeenKey@V1 & PL↦ & SL↦ & #STk1◯ & #GNγkeyv & #GL1◯ & #links1◯ & #OPli1 & #li1∈ESet & #⊒li1p1@V1 &
    #BIGpvl1 & #BIGsvl1 & (%LENpvl1 & %LENsvl1 & %Hstlistk1gen1 & %UBomok1 & %LeV0Vk1V1 & %HGL1gen1 & %li1links1))".

  iAssert (@{V1} OmoEview γkeyv M)%I with "[-]" as "#⊒M@V1".
  { iDestruct "SeenKey@V1" as (???????????) "(Hγg' & keyv↪γ' & ⊒M@V1 & _)".
    rewrite !view_at_objective_iff.
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname.
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iFrame "⊒M@V1". }

  destruct b1; last first.
  { (* `skiplist_find` failed to find the element. Commit `Lookup false` and exit *)
    wp_if. wp_let. wp_op. wp_apply wp_fupd.
    wp_apply (wp_delete with "[$PL↦ †PL]"); [solve_ndisj|simpl;lia|..].
    { iLeft. rewrite LENpvl1 (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
    iIntros "_". wp_seq. wp_op.
    wp_apply (wp_delete with "[$SL↦ †SL]"); [solve_ndisj|simpl;lia|..].
    { iLeft. rewrite LENsvl1 (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
    iIntros "_". wp_pures.

    (* Inv access *)
    iInv "SInv" as ">H" "Hclose".
    iDestruct "H" as (γkn2 γr2 γp2 γgn2 lb2 ub2 ML2 kN2) "(%nodes2 & %LP2 & %LPN2 & %NG2 & Hγg' & Hγr2 & Hγkn2 & Hγp2 & Hγgn2 &
      HkN2 & Hnodes2 & HLP2 & HLnode2 & #TNG2 & (%VALdom2 & %VALLP2 & %SubLPN2NG2 & %LPl2 & %LTlb2ub2))".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn2 γr2 γp2 γgn2 lb2 ub2 ML2. clear EQgname. iClear "Hγg'".

    have keyvkN2 : keyv ∈ dom kN2 by apply VALdom2; lia.
    rewrite elem_of_dom in keyvkN2. destruct keyvkN2 as [x HkN2keyv].
    iDestruct (big_sepM_lookup_acc with "HkN2") as "[H HkN2]"; [exact HkN2keyv|].
    iDestruct "H" as (?? Ek2 omok2 γkeyvg GL2) "([-> %EQlenGL2] & #GNγkeyv' & keyv↪γ' &
      Mkeyv● & GL2● & HGL2 & HBlinks2)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iDestruct (OmoGname_agree with "GNγkeyv GNγkeyv'") as %->. iClear "GNγkeyv'".

    iMod "AU" as (?) "[H [_ Commit]]".
    iDestruct "H" as (???????????) "(Hγg' & keyv↪γ' & Mkeyv●')".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iDestruct (OmoAuth_agree with "Mkeyv● Mkeyv●'") as %(_ & <- & <- & <-).
    iCombine "Mkeyv● Mkeyv●'" as "Mkeyv●".
    iDestruct (OmoAuth_Linearizable with "Mkeyv●") as %OMO_GOODk2.
    apply omo_stlist_length in OMO_GOODk2 as EQlenSTk2.

    set opId := length Ek2.
    set M' := {[opId]} ∪ M.
    set eVop := mkOmoEvent (Lookup false) V1 M'.

    iDestruct (OmoAuth_OmoSnapStates with "Mkeyv● STk1◯") as %[LEomok2 LEstlistk12].

    (* Insert a new event *)
    iMod (OmoAuth_insert_ro_gen_no_Token with "Mkeyv● ⊒M@V1 []") as "(Mkeyv● & #⊒M'@V1 & _ & #opId✓eVop & RCOMMIT)".
    { have ? : step opId eVop (false, Vk1) (false, Vk1).
      { eapply per_key_step_Lookup; try done. subst eVop. simpl. solve_lat. }
      iPureIntro. split_and!; try done.
      - eapply prefix_lookup_Some; try done.
      - rewrite /OmoUBgen. intros. apply UBomok1 in H as [eidx [Heidx LT]].
        exists eidx. split; [|done]. eapply lookup_omo_mono; try done. }

    set Ek2' := Ek2 ++ [eVop].
    set omok2' := omo_insert_r omok2 gen1 opId.

    iAssert (|==> OmoHbToken γkeyv γskeyv Ek2' omok2' GL2.*2 opId _ ∗
      [∗ list] li' ∈ (li1 :: p1),
        OmoHbSingletonS γr γgn γkeyv li'.(node) opId li'.(eid) ∗
        EdgeSetInv γr γgn li' (EdgeSetInvHb γkn γr γgn γkeyv li' opId))%I
            with "[Mkeyv●]" as ">[Mkeyv● #opId⊒li1p1]".
    { iDestruct "⊒li1p1@V1" as "[[⊒li1@V1 EInv⊒li1@V1] ⊒p1@V1]".
      iMod (OmoHbSingletonS_new with "Mkeyv● opId✓eVop ⊒li1@V1") as "[Mkeyv● #opId⊒li1]"; [done|].
      iMod (EdgeSetInvHb_new with "Mkeyv● opId✓eVop EInv⊒li1@V1") as "[Mkeyv● #EInvopId⊒li1]"; [done|].
      iMod (OldestPathHb_new with "Mkeyv● opId✓eVop ⊒p1@V1") as "[Mkeyv● opId⊒p1]"; [done|].
      iModIntro. iFrame "opId⊒li1 EInvopId⊒li1 Mkeyv● opId⊒p1". }

    iDestruct (OmoHbToken_finish with "Mkeyv●") as "[Mkeyv● Mkeyv●']".

    have LTgen1 : gen1 < length omok2.
    { apply lookup_lt_Some in Hstlistk1gen1.
      apply prefix_length in LEstlistk12 as H.
      rewrite EQlenSTk2. clear -Hstlistk1gen1 H.
      (* FIXME: naive `lia` does not work *)
      have H' : ∀ (a b c : nat), a < b → b ≤ c → a < c by lia.
      by eapply H'. }

    (* Do an actual commit *)
    iMod ("Commit" $! false with "[$⊒V1 Mkeyv●' RCOMMIT]") as "HΦ".
    { iSplitL "Mkeyv●'"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
      - repeat iExists _. iFrame "HMl keyv↪γ". iFrame "#".
        iDestruct (view_at_elim with "⊒V1 ⊒M'@V1") as "$". done.
      - iPureIntro. solve_lat. }

    (* Close the invariant *)
    iMod ("Hclose" with "[-HΦ]") as "_".
    { iNext. repeat iExists _.
      iFrame "Hγg Hγr2 Hγkn2 Hγp2 Hγgn2 Hnodes2 HLP2 HLnode2 TNG2". iSplitL.
      - iApply "HkN2". repeat iExists _. iFrame "GL2● HGL2 GNγkeyv keyv↪γ Mkeyv●".
        iSplit. { iPureIntro. split; [done|]. rewrite omo_insert_r_length. done. }

        iApply (HbLinks_insert_r with "HBlinks2"); [done|].
        repeat iExists _. iFrame "GL1◯ links1◯ li1∈ESet OPli1 opId⊒li1p1". done.
      - iPureIntro. split_and!; try done. }

    iModIntro. by iApply "HΦ". }

  (* We found an element. Now we try logical deletion from the uppermost level *)
  wp_pures. rewrite shift_0.
  destruct svl1 as [|sv1 svl1]. { simpl in LENsvl1. lia. }
  rewrite own_loc_na_vec_cons. iDestruct "SL↦" as "[SL↦ SL₁↦]".
  wp_read. wp_pures.

  iDestruct "BIGsvl1" as "[H BIGsvl1]".
  iDestruct "H" as (sn1 keyv1 Glvl1 γl1 genk1 Vkn1) "((-> & _ & %Hγl1 & %LeVkn1V1 & <- & ->) & [%nxt1 HMsn1] & [%γsn1 Tsn1] & ⊒Msn1)".
  wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_bind (! _)%E.

  (* Inv access to get non-atomic points to *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn2 γr2 γp2 γgn2 lb2 ub2 ML2 kN2) "(%nodes2 & %LP2 & %LPN2 & %NG2 & Hγg' & Hγr2 & Hγkn2 & Hγp2 & Hγgn2 &
    HkN2 & Hnodes2 & HLP2 & HLnode2 & #TNG2 & (%VALdom2 & %VALLP2 & %SubLPN2NG2 & %LPl2 & %LTlb2ub2))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn2 γr2 γp2 γgn2 lb2 ub2 ML2. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tsn1") as %γsn1nodes2.
  iDestruct (big_sepS_elem_of_acc with "Hnodes2") as "[H Hnodes2]"; [exact γsn1nodes2|].
  iDestruct "H" as (??????) "(#T & #HM & Pures & RESsn1 & BIG)".
  iDestruct (NodeTracked'_agree_1 with "Tsn1 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMsn1 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  iDestruct (NodeResource_dup with "RESsn1") as "[RESsn1 RESsn1']".
  iDestruct ("Hnodes2" with "[Pures BIG RESsn1']") as "Hnodes2".
  { repeat iExists _. iFrame "Tsn1 HMsn1 Pures RESsn1' BIG". }

  iDestruct (view_at_mono_2 _ V1 with "RESsn1") as "RESsn1"; [solve_lat|].
  iDestruct (NodeResource_dup with "RESsn1") as "RESsn1".
  iDestruct (view_at_elim with "⊒V1 RESsn1") as "[RESsn1 RESsn1']".
  iDestruct "RESsn1'" as "(_ & #⊒Glvl1 & (%q1 & _ & sn1₁↦ & sn1₂↦))". wp_read.

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 Hγgn2 HkN2 HLP2 HLnode2 Hnodes2]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  (* Perform logical deletion on all upper levels except for bottom level *)
  iModIntro. wp_let.
  destruct (decide (sn1 = l)) as [->|NEQsn1l].
  { iDestruct "HMl" as (??) "HMl".
    iDestruct (meta_agree with "HMsn1 HMl") as %EQmeta.
    inversion EQmeta. lia. }
  wp_apply (skiplist_delete_upper_level_spec N with "⊒V1 Hγg SInv Tsn1 HMsn1 RESsn1"); [done|lia|done|].
  iIntros (V2) "(#⊒V2 & %LeV1V2 & #BIGSeenLogDel)".
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_pures.
  rewrite shift_0. wp_bind (!ʳˡˣ _)%E.

  (* Inv access *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn3 γr3 γp3 γgn3 lb3 ub3 ML3 kN3) "(%nodes3 & %LP3 & %LPN3 & %NG3 & Hγg' & Hγr3 & Hγkn3 & Hγp3 & Hγgn3 &
    HkN3 & Hnodes3 & HLP3 & HLnode3 & #TNG3 & (%VALdom3 & %VALLP3 & %SubLPN3NG3 & %LPl3 & %LTlb3ub3))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn3 γr3 γp3 γgn3 lb3 ub3 ML3. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr3 Tsn1") as %γsn1nodes3.
  iDestruct (big_sepS_elem_of_acc with "Hnodes3") as "[H Hnodes3]"; [exact γsn1nodes3|].
  iDestruct "H" as (??????) "(#T & #HM & (%Glvl1γsn1 & %LElenGlvl1 & %EQlenGlvl1) & Res & BIG)".
  iDestruct (NodeTracked'_agree_1 with "Tsn1 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMsn1 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  rewrite list_lookup_fmap_Some in Glvl1γsn1. destruct Glvl1γsn1 as [x [H1 EQ1]].
  rewrite list_lookup_fmap_Some in H1. destruct H1 as [[[y γsns1] γw1] [H0Glvl1 EQ2]].
  simpl in *. subst x. simpl in EQ1. subst y.
  iDestruct (big_sepL_lookup_acc with "BIG") as "[H BIG]"; [exact H0Glvl1|]. simpl.
  iDestruct "H" as (El3 omol3 mol3 Vb3) "(Ml3● & omol3↦ & Hγw1● & #Linkl3 & Lastl3)".
  rewrite decide_True; [|lia].

  iDestruct (big_sepL_lookup with "⊒Glvl1") as "⊒Ml3"; [exact H0Glvl1|]. rewrite shift_0 /=.
  wp_apply (append_only_loc_relaxed_read with "[$Ml3● $⊒Ml3 $omol3↦ $⊒V2]"); [solve_ndisj|].
  iIntros (el3 genl3 vl3 Vl3 V3 eVl3 eVln3)
    "(Pures & Ml3● & _ & #UBl3 & #el3✓eVl3 & _ & #el3=eln3 & #⊒V3 & _ & #⊒Ml3@V3 & omol3↦)".
  iDestruct "Pures" as %(Eqgenl3 & eVl3EV & LeV2V3 & eVln3EV & eVln3SYNC).

  iDestruct (big_sepL_lookup with "Linkl3") as "H"; [exact Eqgenl3|].
  iDestruct "H" as (? node3 tval3 Vm3 ???) "(el3✓eVl3' & [%eVl3EV' _] & _)".
  iDestruct (OmoEinfo_agree with "el3✓eVl3 el3✓eVl3'") as %<-. iClear "el3✓eVl3'".
  rewrite eVl3EV in eVl3EV'. inversion eVl3EV'. subst vl3 Vl3. clear eVl3EV' keyv' Vk' Glvl'.

  (* Close the invariant *)
  iDestruct ("BIG" with "[Ml3● omol3↦ Hγw1● Lastl3]") as "BIG".
  { repeat iExists _. rewrite shift_0. iFrame "Ml3● omol3↦".
    rewrite omo_insert_r_write_op decide_True; [|lia].
    iFrame "Hγw1● Linkl3 Lastl3". }
  iDestruct ("Hnodes3" with "[Res BIG]") as "Hnodes3".
  { repeat iExists _. iFrame "Tsn1 HMsn1 Res BIG". iPureIntro. split_and!; try done.
    rewrite !list_lookup_fmap H0Glvl1. done. }
  iMod ("Hclose" with "[Hγr3 Hγkn3 Hγp3 Hγgn3 HkN3 HLP3 HLnode3 Hnodes3]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  (* Prepare loop on `skiplist_delete_bottom_level` *)
  iModIntro. wp_op. wp_let. clear eVln3EV eVln3SYNC. iClear "el3=eln3 UBl3".
  iLöb as "IH" forall (genl3 el3 omol3 eVl3 node3 tval3 Vm3 Eqgenl3 eVl3EV) "el3✓eVl3 Linkl3".
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read.
  wp_pures. rewrite shift_0. wp_bind (casʳᵃ(_,_,_))%E.

  (* Now perform logical deletion on the bottom level *)
  (* Inv access *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn4 γr4 γp4 γgn4 lb4 ub4 ML4 kN4) "(%nodes4 & %LP4 & %LPN4 & %NG4 & Hγg' & Hγr4 & Hγkn4 & Hγp4 & Hγgn4 &
    HkN4 & Hnodes4 & HLP4 & HLnode4 & #TNG4 & (%VALdom4 & %VALLP4 & %SubLPN4NG4 & %LPl4 & %LTlb4ub4))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn4 γr4 γp4 γgn4 lb4 ub4 ML4. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr4 Tsn1") as %γsn1nodes4.
  iDestruct (big_sepS_delete with "Hnodes4") as "[H Hnodes4]"; [exact γsn1nodes4|].
  iDestruct "H" as (??????) "(#T & #HM & _ & Res & BIGGlvl1)".
  iDestruct (NodeTracked'_agree_1 with "Tsn1 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMsn1 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  iDestruct (big_sepL_lookup_acc with "BIGGlvl1") as "[H BIGGlvl1]"; [exact H0Glvl1|]. simpl.
  iDestruct "H" as (El4 omol4 mol4 Vb4) "(Ml4● & omol4↦ & Hγw1● & #Linkl4 & Lastl4)".
  rewrite decide_True; [|lia]. rewrite shift_0.
  iDestruct (OmoAuth_Linearizable with "Ml4●") as %OMO_GOODl4.
  iDestruct (OmoSnapOmo_get with "Ml4●") as "#Ml4◯".

  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅ with "[$Ml4● $omol4↦ $⊒Ml3 $⊒V3]"); try done; [solve_ndisj|].
  iIntros (b4 el4 genl4 vl4 Vl4 V4 mol4' omol4' eVl4 eVln4)
    "(Pures & _ & #el4✓eVl4 & #eln4✓eVln4 & Ml4● & #⊒V4 & #⊒Ml4@V4 & omol4↦ & CASE)".
  iDestruct "Pures" as %(Eqgenl4 & eVl4EV & LeV3V4).
  iDestruct "CASE" as "[(Pures & _) | [Pures Vw4]]".
  { (* CAS failed *)
    iDestruct "Pures" as %(-> & NEqvl4 & -> & Homol4 & eVln4EV & eVln4SYNC).

    (* Close the invariant *)
    iDestruct ("BIGGlvl1" with "[Ml4● omol4↦ Hγw1● Lastl4]") as "BIGGlvl1".
    { repeat iExists _. rewrite shift_0. iFrame "Ml4● omol4↦".
      rewrite Homol4 omo_insert_r_write_op decide_True; [|lia].
      iFrame "Hγw1● Lastl4 Linkl4". }
    iDestruct (big_sepS_delete_2 with "[Res BIGGlvl1] Hnodes4") as "Hnodes4".
    { repeat iExists _. iFrame "Tsn1 HMsn1 Res BIGGlvl1".
      iPureIntro. split_and!; try done. rewrite !list_lookup_fmap H0Glvl1. done. }
    iMod ("Hclose" with "[Hγr4 Hγkn4 Hγp4 Hγgn4 HkN4 HLP4 HLnode4 Hnodes4]") as "_".
    { repeat iExists _. iFrame "∗#%". done. }

    iModIntro. wp_pures. rewrite shift_0. wp_bind (!ᵃᶜ _)%E.

    (* Perform tag check *)
    (* Inv access *)
    iInv "SInv" as ">H" "Hclose".
    iDestruct "H" as (γkn5 γr5 γp5 γgn5 lb5 ub5 ML5 kN5) "(%nodes5 & %LP5 & %LPN5 & %NG5 & Hγg' & Hγr5 & Hγkn5 & Hγp5 & Hγgn5 &
      HkN5 & Hnodes5 & HLP5 & HLnode5 & #TNG5 & (%VALdom5 & %VALLP5 & %SubLPN5NG5 & %LPl5 & %LTlb5ub5))".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn5 γr5 γp5 γgn5 lb5 ub5 ML5. clear EQgname. iClear "Hγg'".

    iDestruct (ReachableInv_NodeTracked' with "Hγr5 Tsn1") as %γsn1nodes5.
    iDestruct (big_sepS_delete with "Hnodes5") as "[H Hnodes5]"; [exact γsn1nodes5|].
    iDestruct "H" as (??????) "(#T & #HM & _ & Res & BIGGlvl1)".
    iDestruct (NodeTracked'_agree_1 with "Tsn1 T") as %<-. iClear "T".
    iDestruct (meta_agree with "HMsn1 HM") as %EQmeta. inversion EQmeta.
    subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

    iDestruct (big_sepL_lookup_acc with "BIGGlvl1") as "[H BIGGlvl1]"; [exact H0Glvl1|]. simpl.
    iDestruct "H" as (El5 omol5 mol5 Vb5) "(Ml5● & omol5↦ & Hγw1● & #Linkl5 & Lastl5)".
    rewrite decide_True; [|lia]. rewrite shift_0.

    wp_apply (append_only_loc_acquire_read with "[$Ml5● $⊒Ml3 $omol5↦ $⊒V4]"); [solve_ndisj|].
    iIntros (el5 genl5 vl5 Vl5 V5 eVl5 eVln5)
      "(Pures & Ml5● & _ & #UBl5 & #el5✓eVl5 & _ & #el5=eln5 & #⊒V5 & #⊒Ml5@V5 & omol5↦)".
    iDestruct "Pures" as %(Eqgenl5 & eVl5EV & LeV4Vl5V5 & eVln5EV & eVln5SYNC).

    iDestruct (big_sepL_lookup with "Linkl5") as "H"; [exact Eqgenl5|].
    iDestruct "H" as (? node5 tval5 Vm5 keyv5 Vk5 Glvl5) "(el5✓eVl5' & [%eVl5EV' %CASEtval5] & _ & HMnode5 & Tnode5 &
      (%NZGlvl5 & %LeVk5Vm5 & _) & %LTkeyvkeyv5 & #⊒el5@Vm5 & #EInv⊒el5 & el5↦ₗnode5 & LTBOel5 & BIGLTBO)".
    iDestruct (OmoEinfo_agree with "el5✓eVl5 el5✓eVl5'") as %<-. iClear "el5✓eVl5'".
    rewrite eVl5EV in eVl5EV'. inversion eVl5EV'. subst vl5 Vl5. clear eVl5EV'.

    (* Case analysis on `tval5 = 0 ∨ tval5 = 1` *)
    destruct CASEtval5 as [-> | [-> _]].
    { (* If we got untagged link, then we retry the logical deletion *)
      (* Close the invariant *)
      iDestruct ("BIGGlvl1" with "[Ml5● omol5↦ Hγw1● Lastl5]") as "BIGGlvl1".
      { repeat iExists _. rewrite shift_0. iFrame "Ml5● omol5↦".
        rewrite omo_insert_r_write_op decide_True; [|lia].
        iFrame "Hγw1● Linkl5 Lastl5". }
      iDestruct (big_sepS_delete_2 with "[Res BIGGlvl1] Hnodes5") as "Hnodes5".
      { repeat iExists _. iFrame "Tsn1 HMsn1 Res BIGGlvl1".
        iPureIntro. split_and!; try done. rewrite !list_lookup_fmap H0Glvl1. done. }
      iMod ("Hclose" with "[Hγr5 Hγkn5 Hγp5 Hγgn5 HkN5 HLP5 HLnode5 Hnodes5]") as "_".
      { repeat iExists _. iFrame "∗#%". done. }

      iModIntro. wp_let. wp_if. wp_pure _. wp_pure _. wp_if.
      by iApply ("IH" $! genl5 el5 omol5 eVl5 node5 0%Z Vm5
        with "[] [] AU †PL †SL PL↦ SL↦ SL₁↦ sn1₁↦ sn1₂↦ el5✓eVl5 Linkl5"). }

    (** We got tagged link. We commit `Lookup false` since we already observed deletion of a value *)
    (** Note: `skiplist_find_spec` guarantees we were able to insert a new event
        for `Lookup true` in `gen1`th generation.
        So, in this case, we can safely insert `Lookup false` in `gen1 + 1`th generation
        without difficult reasoning. *)
    iClear "IH". simpl. iDestruct "LTBOel5" as (Vkd5) "[LTBOel5 %LeVkd5Vm5]".

    have keyvkN5 : keyv ∈ dom kN5 by apply VALdom5; lia.
    rewrite elem_of_dom in keyvkN5. destruct keyvkN5 as [x HkN5keyv].
    iDestruct (big_sepM_lookup_acc with "HkN5") as "[H HkN5]"; [exact HkN5keyv|].
    iDestruct "H" as (?? Ek5 omok5 γkeyvg GL5) "([-> %EQlenGL5] & #GNγkeyv' & keyv↪γ' &
      Mkeyv● & GL5● & HGL5 & HBlinks5)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iDestruct (OmoGname_agree with "GNγkeyv GNγkeyv'") as %->. iClear "GNγkeyv'".

    iMod "AU" as (?) "[H [_ Commit]]".
    iDestruct "H" as (???????????) "(Hγg' & keyv↪γ' & Mkeyv●')".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iDestruct (OmoAuth_agree with "Mkeyv● Mkeyv●'") as %(_ & <- & <- & <-).
    iCombine "Mkeyv● Mkeyv●'" as "Mkeyv●".
    iDestruct (OmoAuth_Linearizable with "Mkeyv●") as %OMO_GOODk5.
    apply omo_stlist_length in OMO_GOODk5 as EQlenSTk5.

    set opId := length Ek5.
    set M' := {[opId]} ∪ M.
    set eVop := mkOmoEvent (Lookup false) V5 M'.

    iDestruct (OmoAuth_OmoSnapStates with "Mkeyv● STk1◯") as %[LEomok5 LEstlistk5].
    iDestruct (view_at_mono_2 _ V5 with "⊒M@V1") as "⊒M@V5"; [solve_lat|].
    iAssert (⌜ GL5.*2 !! (gen1 + 1)%nat = Some (false, Vkd5) ⌝)%I with "[-]" as %Hstlistk5.
    { iDestruct "LTBOel5" as (??????) "(keyv↪γ' & GNγk & IDXSgen & links◯ & %Hiel5)".
      iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
      iDestruct (OmoGname_agree with "GNγkeyv GNγk") as %<-. iClear "GNγk".
      iDestruct (mono_list_auth_idx_lookup with "GL5● IDXSgen") as %GL5Sgen1.
      iPureIntro. rewrite list_lookup_fmap GL5Sgen1. done. }

    (* Insert a new event *)
    iMod (OmoAuth_insert_ro_gen_no_Token with "Mkeyv● ⊒M@V5 []") as "(Mkeyv● & #⊒M'@V5 & _ & #opId✓eVop & RCOMMIT)".
    { have ? : step opId eVop (false, Vkd5) (false, Vkd5).
      { eapply per_key_step_Lookup; try done. subst eVop. simpl. solve_lat. }
      iPureIntro. split_and!; try done.
      rewrite /OmoUBgen. intros. apply UBomok1 in H. des. exists eidx. split; [|lia].
      by eapply lookup_omo_mono. }

    set Ek5' := Ek5 ++ [eVop].
    set omok5' := omo_insert_r omok5 (gen1 + 1) opId.
    set li5 := Link γsn1 el5.

    (* Create `OmoHbSingletonS` resources *)
    iDestruct (view_at_mono_2 _ V5 with "⊒el5@Vm5") as "⊒el5@V5"; [solve_lat|].
    iMod (OmoHbSingletonS_new with "Mkeyv● opId✓eVop ⊒el5@V5") as "[Mkeyv● #opId⊒el5]"; [done|].
    iMod (EdgeSetInvHb_new with "Mkeyv● opId✓eVop EInv⊒el5") as "[Mkeyv● #EInvopId⊒el5]".
    { subst eVop. simpl. solve_lat. }

    iDestruct "LTBOel5" as (??????) "(keyv↪γ' & GNγk & IDXSgen1 & links◯ & %Hi)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iDestruct (OmoGname_agree with "GNγkeyv GNγk") as %<-. iClear "GNγk".

    iDestruct (NodeResource_dup with "Res") as "[Res Res']".
    iDestruct (view_at_mono_2 _ V5 with "Res'") as "[Seen _]"; [solve_lat|].
    iDestruct "Seen" as (psn1) "[OPsn1' #BIG⊒psn1@V5]".
    iAssert (OldestPath γr γsn1 psn1)%I with "[OPsn1']" as "#OPsn1".
    { iClear "#". rewrite view_at_objective_iff. iFrame. } iClear "OPsn1'".
    iMod (OldestPathHb_new with "Mkeyv● opId✓eVop BIG⊒psn1@V5") as "[Mkeyv● BIGHBpsn1]"; [solve_lat|].

    iDestruct (OmoHbToken_finish with "Mkeyv●") as "[Mkeyv● Mkeyv●']".

    have LTSgen1 : gen1 + 1 < length omok5.
    { apply lookup_lt_Some in Hstlistk5.
      apply prefix_length in LEstlistk5 as H.
      rewrite EQlenSTk5.
      (* FIXME: naive `lia` does not work *)
      have H' : ∀ (a b c : nat), a < b → b ≤ c → a < c by lia.
      by eapply H'. }

    (* Do an actual commit *)
    iMod ("Commit" $! false with "[$⊒V5 Mkeyv●' RCOMMIT]") as "HΦ".
    { iSplitL "Mkeyv●'"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
      - repeat iExists _. iFrame "keyv↪γ Hγg SInv Tγh Iγh HMl ⊒Mh0 ⊒Vkl".
        iDestruct (view_at_elim with "⊒V5 ⊒M'@V5") as "$". done.
      - iPureIntro. clear -LeV0Vk1V1 LeV1V2 LeV2V3 LeV3V4 LeV4Vl5V5. solve_lat. }

    (* Close the invariant *)
    iDestruct ("BIGGlvl1" with "[Ml5● omol5↦ Hγw1● Lastl5]") as "BIGGlvl1".
    { repeat iExists _. rewrite shift_0. iFrame "Ml5● omol5↦".
      rewrite omo_insert_r_write_op decide_True; [|lia].
      iFrame "Hγw1● Lastl5 Linkl5". }
    iDestruct (big_sepS_delete_2 with "[Res BIGGlvl1] Hnodes5") as "Hnodes5".
    { repeat iExists _. iFrame "Tsn1 HMsn1 Res BIGGlvl1".
      iPureIntro. split_and!; try done. rewrite !list_lookup_fmap H0Glvl1. done. }

    iMod ("Hclose" with "[-HΦ †PL †SL PL↦ SL↦ SL₁↦ sn1₁↦ sn1₂↦]") as "_".
    { iNext. repeat iExists _.
      iFrame "Hγg Hγr5 Hγkn5 Hγp5 Hγgn5 Hnodes5 HLP5 HLnode5 TNG5". iSplitL.
      - iDestruct (mono_list_lb_own_get with "GL5●") as "#GL5◯".
        iDestruct (mono_list_auth_idx_lookup with "GL5● IDXSgen1") as %GL5Sgen1.
        iApply "HkN5". repeat iExists _. iFrame "GL5● HGL5 GNγkeyv keyv↪γ Mkeyv●".
        iSplit. { iPureIntro. split; [done|]. rewrite omo_insert_r_length. done. }

        iApply (HbLinks_insert_r with "HBlinks5"); [done|].
        repeat iExists _. iFrame "GL5◯ links◯". iSplit; [done|]. iFrame "OPsn1". iSplit.
        { repeat iExists _. iFrame "Tsn1 el5✓eVl5". iSplit; last iSplit.
          - repeat iExists _. iFrame "HMsn1".
          - iDestruct "HMnode5" as (??) "H". repeat iExists _. iFrame "H".
          - iPureIntro. rewrite eVl5EV. split; try done. }

        iApply big_sepL_cons. iFrame "BIGHBpsn1 opId⊒el5 EInvopId⊒el5".
      - iPureIntro. split_and!; try done. }

    iModIntro. iClear "#". wp_let. wp_if. wp_pure _. wp_pure _. wp_if. wp_let. wp_op.
    wp_apply (wp_delete with "[$PL↦ †PL]"); [solve_ndisj|simpl;lia|..].
    { iLeft. rewrite LENpvl1 (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
    iIntros "_". wp_seq. wp_op. iCombine "SL↦ SL₁↦" as "SL↦". rewrite -own_loc_na_vec_cons.
    wp_apply (wp_delete with "[$SL↦ †SL]"); [solve_ndisj|simpl;lia|..].
    { iLeft. simpl. rewrite LENsvl1 (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
    iIntros "_". wp_pures. by iApply "HΦ". }

  (* Logical deletion success. Commit `Delete` event *)
  iClear "IH". iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "Vw4" as (Vw4 (Eqmol4 & Homol4 & eVln4EV & eVln4SYNC & LeVl4V4 & NEqVl4V4 & NLeV4Vl4 & NEqV3V4 & ->)) "_".

  (* Prove that `sn1` (that we just deleted) is on the latest path from the head *)
  iDestruct "Lastl4" as (elf4 eVlf4 oloc4 tval4) "(#elf4✓eVlf4 & [%LASTelf4 %eVlf4EV] & sn1↪γp)".
  rewrite last_lookup' -omo_write_op_length Eqgenl4 in LASTelf4. inversion LASTelf4. subst elf4. clear LASTelf4.
  iDestruct (OmoEinfo_agree with "el4✓eVl4 elf4✓eVlf4") as %<-. iClear "elf4✓eVlf4".
  rewrite eVl4EV /= in eVlf4EV. inversion eVlf4EV. subst oloc4 tval4. clear eVlf4EV. simpl.
  iDestruct (ghost_map_lookup with "Hγp4 sn1↪γp") as %sn1LPN4.
  apply lookup_gset_to_gmap_Some in sn1LPN4 as [sn1LP4%VALLP4 _].
  apply elem_of_list_lookup in sn1LP4 as [idxsn1 Hidxsn1].
  have NZLP4 : length LP4 ≠ 0 by destruct LP4.

  (* Prove that `sn1` is not the last node in the latest path *)
  iDestruct "HLnode4" as "#HLnode4".
  iAssert (⌜ is_Some (LP4 !! (idxsn1 + 1)%nat) ⌝)%I with "[-]" as %[node4 Hnode4].
  { apply lookup_lt_Some in Hidxsn1 as LTidxsn1.
    destruct (decide (idxsn1 = length LP4 - 1)) as [->|NEQidxsn1]; last first.
    { iPureIntro. rewrite lookup_lt_is_Some. lia. }

    iDestruct "HLnode4" as (????) "[HMLnode %HLnode]".
    rewrite last_lookup' Hidxsn1 in HLnode. inversion HLnode. subst Lnode. clear HLnode.
    iDestruct (meta_agree with "HMsn1 HMLnode") as %EQmeta. inversion EQmeta. lia. }

  (* Access the invariant for `sn1` on the latest path *)
  iDestruct (big_sepL_lookup_acc with "HLP4") as "[H HLP4]"; [exact Hidxsn1|].
  iDestruct ("H" $! node4 with "[]") as "H"; [done|].
  iDestruct "H" as (? γl4 ??? keyv4 ? links4' ??) "(%&%& #Tsn1' & #Tnode4 & #elf✓eVlf & %eVlfEV & _ & Hγw1●' & %LASTelf &
    PBnode4 & %LASTlinks4' & #HMsn1' & #HMnode4 & %LTkeyvkeyv4 & LLILGel4)".
  iDestruct (NodeTracked'_agree_2 with "Tsn1 Tsn1'") as %<-. iClear "Tsn1'".
  iAssert (⌜ genk = gen1 ∧ keyv0 = keyv ∧ γw = γw1 ⌝)%I with "[-]" as %(-> & -> & ->); [|iClear "HMsn1'"].
  { iDestruct "HMsn1'" as (???) "[H %Hγw]".
    iDestruct (meta_agree with "HMsn1 H") as %EQmeta. inversion EQmeta. subst genk keyv0 Vk Glvl nxt. clear EQmeta.
    iPureIntro. split_and!; try done. rewrite list_lookup_fmap H0Glvl1 in Hγw. inversion Hγw. done. }
  iDestruct (mono_list_auth_own_agree with "Hγw1● Hγw1●'") as %[_ <-].
  iCombine "Hγw1● Hγw1●'" as "Hγw1●".
  rewrite last_lookup' -omo_write_op_length Eqgenl4 in LASTelf. inversion LASTelf. subst elf. clear LASTelf.
  iDestruct (OmoEinfo_agree with "el4✓eVl4 elf✓eVlf") as %<-. iClear "elf✓eVlf".
  rewrite eVl4EV in eVlfEV. inversion eVlfEV. subst node4 tval Vmf. clear eVlfEV.

  (* Access per-key invariant for `keyv` *)
  have keyvkN4 : keyv ∈ dom kN4 by apply VALdom4; lia.
  rewrite elem_of_dom in keyvkN4. destruct keyvkN4 as [x HkN4keyv].
  iDestruct (big_sepM_delete with "HkN4") as "[H HkN4]"; [exact HkN4keyv|].
  iDestruct "H" as (?? Ek4 omok4 γkeyvg GL4) "([-> %EQlenGL4] & #GNγkeyv' & keyv↪γ' &
    Mkeyv● & GL4● & SBGL4 & HBLomok4)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
  iDestruct (OmoGname_agree with "GNγkeyv GNγkeyv'") as %<-. iClear "GNγkeyv'".

  rewrite (_: Zseq keyv (keyv4 - 1) = keyv :: Zseq (keyv + 1) (keyv4 - 1)); last first.
  { rewrite (Zseq_split keyv keyv (keyv4 - 1)); try lia.
    rewrite {1}/Zseq (_: Z.to_nat (keyv - keyv + 1) = 1); [|lia]. done. }
  simpl. iDestruct "LLILGel4" as "[H LLILGel4]".
  iDestruct "H" as (GL4') "[LLILGkeyv %Hgen1]".
  rewrite decide_True in Hgen1; [|done]. destruct Hgen1 as [-> LEGL4].
  iDestruct "LLILGkeyv" as (??? γgl4 stl4 links4) "(#keyv↪γ' & #GNγkeyv' & GL4●' &
    %LASTGL4' & Hγgl4 & %LASTlink4)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
  iDestruct (OmoGname_agree with "GNγkeyv GNγkeyv'") as %<-. iClear "GNγkeyv'".
  iDestruct (mono_list_auth_own_agree with "GL4● GL4●'") as %[_ <-].
  iCombine "GL4● GL4●'" as "GL4●".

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
  iDestruct "H" as (???? keyv3 Vk3 Glvl3) "(el4✓eVl4' & [%eVl4EV' _] & _ & HMnode3 & Tnode3 &
    (%LTlenGlvl3 & %LeVk3Vl4 & _) & %LTkeyvkeyv3 & ⊒el4@Vl4 & #EInv⊒el4 & el4↦ₗnode3 & LTBOel4 & BIGLTBO)".
  iDestruct (OmoEinfo_agree with "el4✓eVl4 el4✓eVl4'") as %<-. iClear "el4✓eVl4'".
  rewrite eVl4EV in eVl4EV'. inversion eVl4EV'. subst node' tval Vm. clear eVl4EV'.
  iAssert (⌜ keyv4 = keyv3 ⌝)%I with "[-]" as %->.
  { iDestruct "HMnode4" as (????) "H1". iDestruct "HMnode3" as (??) "H2".
    iDestruct (meta_agree with "H1 H2") as %EQmeta. inversion EQmeta. done. }
  iDestruct "LTBOel4" as (Vk4) "[LTBOel4 %LeVk4Vl4]".

  rewrite bool_decide_true; [|lia].
  iPoseProof "LTBOel4" as (???? links4'' i4) "(keyv↪γ' & GNγk & IDXGL4 & links4''◯ & %Hi4)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
  iDestruct (OmoGname_agree with "GNγkeyv GNγk") as %<-. iClear "GNγk".
  iDestruct (mono_list_auth_idx_lookup with "GL4● IDXGL4") as %LASTGL4.
  rewrite last_lookup' LASTGL4 in LASTGL4'. inversion LASTGL4'. subst γgl stl4. clear LASTGL4'.
  iAssert (⌜ i4 = length links4 - 1 ⌝)%I with "[-]" as %->.
  { iDestruct (mono_list_idx_own_get with "links4''◯") as "IDXi4"; [exact Hi4|].
    iDestruct (mono_list_auth_idx_lookup with "Hγgl4 IDXi4") as %links4i4.
    apply lookup_lt_Some in links4i4 as LTi4.
    destruct (decide (i4 = length links4 - 1)) as [->|NEQi4]; [done|].

    iDestruct (big_sepL_lookup with "SBGL4") as "H"; [exact LASTGL4|].
    iDestruct "H" as (???) "(%EQ & Hγgl4' & BIGSB)". inversion EQ. subst γgl st. clear EQ.
    iDestruct (mono_list_auth_own_agree with "Hγgl4 Hγgl4'") as %[_ <-].
    rewrite last_lookup' in LASTlink4.
    iDestruct (big_sepL_lookup with "BIGSB") as "#GInvSB"; [exact LASTlink4|].
    iDestruct (big_sepL_lookup with "BIGSB") as "#GInvSB'"; [exact links4i4|].

    by iDestruct (GenLinkPrevInv_agree with "GInvSB GInvSB'") as %[_ <-]. }

  (* Insert a new `Delete` event *)
  set opId := length Ek4.
  set M' := {[opId]} ∪ M.
  set eVop := mkOmoEvent Delete V4 M'.

  iDestruct (view_at_mono_2 _ V4 with "⊒M@V1") as "⊒M@V4"; [solve_lat|].
  iMod (OmoAuth_insert_last_no_Token with "Mkeyv● ⊒M@V4 []")
    as "(Mkeyv● & #⊒M'@V4 & #opId✓eVop & _ & WCOMMIT)".
  { have ? : step opId eVop (true, Vk4) (false, V4).
    { apply per_key_step_Delete; try done; solve_lat. }
    iPureIntro. split_and!; try done.
    rewrite fmap_last last_lookup' LASTGL4. done. }

  set Ek4' := Ek4 ++ [eVop].
  set omok4' := omo_append_w omok4 opId [].
  set stlistk4' := GL4.*2 ++ [(false, V4)].
  set li4 := Link γsn1 (length El4).

  (* Update ghost resources *)
  iMod (mono_list_own_alloc [li4]) as (γkg4) "[[Hγkg4 Hγkg4'] #Hγkg4◯]".
  set GL4' := GL4 ++ [(γkg4, (false, V4))].
  iDestruct (mono_list_lb_own_get with "GL4●") as "#GL4◯".
  iMod (mono_list_auth_own_update GL4' with "GL4●") as "[[GL4● GL4●'] #GL4'◯]"; [by apply prefix_app_r|].
  iMod (mono_list_auth_own_update (omo_write_op omol4') with "Hγw1●") as "[[Hγw1● Hγw1●'] #Hγw1◯]".
  { rewrite Homol4 omo_append_w_write_op. by apply prefix_app_r. }

  (* Update resources for reachability analysis *)
  iDestruct (OmoLt_get_append_w _ _ _ _ _ _ (length El4) with "[Ml4●] el4✓eVl4") as "#el4<eln4".
  { rewrite -lookup_omo_wr_event in Eqgenl4. eapply lookup_omo_event_valid in Eqgenl4; [|done].
    unfold not. intros. subst el4. rewrite lookup_lt_is_Some in Eqgenl4. lia. }
  { rewrite Homol4. iFrame. }
  iPoseProof "Tsn1" as "[Tsn1inner _]".
  iDestruct (ShadowedBy_overwrite with "Tsn1inner el4<eln4") as "#el4←eln4".
  iPoseProof "Tnode4" as "[Tγl4inner _]".
  iMod (new_link_to_existing_node with "PBnode4 [] el4←eln4 eln4✓eVln4 [] Tγl4inner") as "[PBnode4 #li4↦ₗγl4]";
    [done|by rewrite eVln4EV|].

  (* TODO: use `LastLinkInLastGen_update'` *)
  iDestruct (view_at_mono_2 _ V4 with "EInv⊒el4") as "EInv⊒el4'"; [solve_lat|].
  iDestruct (view_at_mono_2 _ V4 with "⊒el4@Vl4") as "⊒el4@V4"; [solve_lat|].
  iMod (LastLinkInLastGen_update' _ keyv _ keyv3
    with "HkN4 Hγkn4 el4✓eVl4 Tsn1 el4←eln4 ⊒el4@V4 [] [] LLILGel4 EInv⊒el4'") as "H".
  { lia. } { lia. } { lia. } { rewrite eVl4EV. done. }
  { repeat iExists _. iFrame "HMsn1". } { iFrame "HMnode4". }
  iDestruct "H" as "(HkN4 & Hγkn4 & LLILGeln4 & #BIGEInvSeen)".

  iAssert ([∗ list] keyv'' ∈ Zseq (keyv + 1) (keyv3 - 1),
    ∃ gen V, LinkTrackedByOMO γkn γsn1 (length El4) keyv'' gen (false, V) ∗ ⌜ V ⊑ V4 ⌝)%I
      with "[-]" as "#LTBOeln4".
  { iApply (big_sepL_impl with "LLILGeln4"). iModIntro. iIntros (idx k Hk) "H".
    iDestruct "H" as (GL) "[H %LASTGLst]".
    rewrite decide_False in LASTGLst; [|by apply lookup_Zseq_Some in Hk as [? ?]; lia].
    des. iDestruct (LastLInkInLastGen_LinkTrackedByOMO with "H") as "H"; [done|].
    iExists _,_. iFrame "H". iPureIntro. solve_lat. }

  iMod (mono_list_auth_own_into_pown with "Hγgl4") as "#Hγgl4".
  iDestruct ("HLP4" with "[LLILGeln4 GL4●' Hγkg4' Hγw1●' PBnode4 sn1↪γp]") as "HLP4".
  { iIntros (? Hnode'). rewrite Hnode4 in Hnode'. inversion Hnode'. subst node'. clear Hnode'.
    repeat iExists _. iFrame "Tsn1 Tnode4 eln4✓eVln4 Hγw1●' PBnode4 HMnode4".
    rewrite eVln4EV Homol4 omo_append_w_write_op !last_snoc. iSplit; [done|]. simpl. iFrame "sn1↪γp".
    iSplit; [done|]. iSplit; [done|]. iSplit; last iSplit.
    { repeat iExists _. iFrame "HMsn1". iPureIntro. rewrite list_lookup_fmap H0Glvl1. done. } { done. }
    rewrite (_: Zseq keyv (keyv3 - 1) = keyv :: Zseq (keyv + 1) (keyv3 - 1)); last first.
    { rewrite (Zseq_split keyv keyv (keyv3 - 1)); try lia.
      rewrite {1}/Zseq (_: Z.to_nat (keyv - keyv + 1) = 1); [|lia]. done. }
    simpl. iSplitR "LLILGeln4".
    - iExists GL4'. iSplitL; last first.
      { iPureIntro. rewrite decide_True; [|lia]. split_and!.
        - rewrite app_length /=. lia.
        - rewrite app_length /=. lia.
        - exists V4. rewrite fmap_app last_snoc /=. done. }
      repeat iExists _. iFrame "keyv↪γ GNγkeyv GL4●' Hγkg4'". rewrite last_snoc. done.
    - iApply (big_sepL_impl with "LLILGeln4"). iModIntro. iIntros (i keyv'' Hi) "H".
      iDestruct "H" as (GL) "[LLILGk %Pure]". iExists _. iFrame "LLILGk". iPureIntro.
      apply lookup_Zseq_Some in Hi. rewrite decide_False; [|lia].
      rewrite decide_False in Pure; [|lia]. des. exists V. split; [done|]. solve_lat. }

  (* TODO: use EdgeSetInvSeen_get *)
  destruct (decide (Link γsn1 el4 = li4)) as [EQli4|NEQli4].
  { inversion EQli4. subst el4.
    iDestruct (OmoEinfo_agree with "el4✓eVl4 eln4✓eVln4") as %<-.
    rewrite eVln4EV in eVl4EV. inversion eVl4EV. }
  iDestruct (EdgeSetInvSeen_get li4 keyv keyv keyv3 with "keyv↪γ GNγkeyv GL4● SBGL4 Hγgl4 Hγkg4
    EInv⊒el4' el4✓eVl4 Tsn1 [] [] ⊒el4@V4") as "#EInvSeenli4".
  { rewrite last_lookup'. done. } { done. } { rewrite eVl4EV. done. } { lia. } { done. }
  { repeat iExists _. iFrame "HMsn1". } { iFrame "HMnode4". }

  iAssert (@{V4} EdgeSetInv γr γgn li4 (EdgeSetInvSeen γkn γr γgn li4))%I with "[-]" as "#EInvli4".
  { repeat iExists _. iFrame "eln4✓eVln4 Tsn1". rewrite eVln4EV. iSplit; [done|].
    iSplitR; last iSplitR.
    - repeat iExists _. iFrame "HMsn1". done.
    - iDestruct "HMnode3" as (??) "HM". repeat iExists _. iFrame "HM". done.
    - rewrite (_: Zseq keyv (keyv3 - 1) = keyv :: Zseq (keyv + 1) (keyv3 - 1)); last first.
      { rewrite (Zseq_split keyv keyv (keyv3 - 1)); try lia.
        rewrite {1}/Zseq (_: Z.to_nat (keyv - keyv + 1) = 1); [|lia]. done. }
      simpl. iFrame "EInvSeenli4 BIGEInvSeen". }

  (* Create `OmoHb` resources *)
  iMod (OmoHbSingletonS_new with "Mkeyv● opId✓eVop ⊒el4@V4") as "[Mkeyv● #opId⊒el4]"; [done|].
  iMod (EdgeSetInvHb_new with "Mkeyv● opId✓eVop EInv⊒el4") as "[Mkeyv● #EInvopId⊒el4]"; [solve_lat|].
  iDestruct (NodeResource_dup with "Res") as "[Res Res']".
  iDestruct (view_at_mono_2 _ V4 with "Res'") as "[H _]"; [solve_lat|].
  iDestruct "H" as (p4) "[#OPγsn1' #⊒p4@V4]".
  iDestruct (view_at_elim with "⊒V4 OPγsn1'") as "#OPγsn1". iClear "OPγsn1'".
  iMod (OldestPathHb_new with "Mkeyv● opId✓eVop ⊒p4@V4") as "[Mkeyv● #opId⊒p4]"; [done|].

  iAssert (@{V4} OmoSeenEventS γr γgn γsn1 (length El4))%I with "[-]" as "#⊒eln4@V4".
  { iSplitL; [iExists (length El4); iSplit|].
    - iApply view_at_objective_iff. iApply (OmoEq_get_from_Einfo with "eln4✓eVln4").
    - iApply (OmoEview_mono_obj with "⊒Ml4@V4"); set_solver-.
    - repeat iExists _. iFrame "eln4✓eVln4". rewrite eVln4EV. iSplit; [done|]. simpl.
      repeat iExists _. iFrame "Tsn1 HMsn1".
      iDestruct (view_at_objective_iff _ V4 with "BIGSeenLogDel") as "Res".
      iAssert (@{V4} ⊒V4)%I with "[]" as "⊒V4@V4"; [done|].
      iCombine "Res ⊒V4@V4" as "Res'". iApply (view_at_mono with "Res'"); [done|].
      iIntros "[#BIG #⊒V4]". iApply (big_sepL_impl with "BIG"). iModIntro.
      iIntros (???) "H". iDestruct "H" as (????) "(H1 & H2 & H3 & H4 & H5)".
      iDestruct (view_at_mono_2 _ V4 with "H5") as "H5"; [solve_lat|].
      iDestruct (view_at_elim with "⊒V4 H5") as "H5".
      repeat iExists _. iFrame "H1 H2 H3 H4 H5". }
  iMod (OmoHbSingletonS_new with "Mkeyv● opId✓eVop ⊒eln4@V4") as "[Mkeyv● #opId⊒eln4]"; [done|].
  iMod (EdgeSetInvHb_new with "Mkeyv● opId✓eVop EInvli4") as "[Mkeyv● #EInvHbli4]"; [solve_lat|].
  iDestruct (OmoHbToken_finish with "Mkeyv●") as "[Mkeyv● Mkeyv●']".

  (* Do an actual commit *)
  iMod ("Commit" $! true with "[$⊒V4 Mkeyv●' WCOMMIT]") as "HΦ".
  { iSplitL "Mkeyv●'"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
    - repeat iExists _. iFrame "keyv↪γ Hγg SInv Tγh Iγh HMl ⊒Mh0 ⊒Vkl".
      iDestruct (view_at_elim with "⊒V4 ⊒M'@V4") as "$". done.
    - iPureIntro. clear -LeV0Vk1V1 LeV1V2 LeV2V3 LeV3V4. solve_lat. }

  (* Close the invariant *)
  iDestruct ("BIGGlvl1" with "[Ml4● omol4↦ Hγw1●]") as "BIGGlvl1".
  { repeat iExists _. rewrite shift_0. iFrame "Ml4● omol4↦ Hγw1●". iSplitL; last first.
    { repeat iExists _. iFrame "eln4✓eVln4". rewrite Homol4 omo_append_w_write_op last_snoc eVln4EV.
      iSplit; [done|]. simpl. iIntros (EQ). subst sn1.
      iDestruct "HMl" as (??) "HM".
      iDestruct (meta_agree with "HM HMsn1") as %EQmeta. inversion EQmeta. lia. }
    rewrite decide_True; [|lia]. rewrite Homol4 omo_append_w_write_op.
    iApply big_sepL_snoc. iFrame "Linkl4".

    repeat iExists _. iFrame "eln4✓eVln4 LTBOeln4 ⊒eln4@V4 HMnode3 Tnode3 EInvli4". rewrite eVln4EV.
    iSplit; last iSplitR; last iSplit; last iSplit; last iSplit.
    - iPureIntro. split; [done|]. by right.
    - apply lookup_lt_Some in Eqgenl4 as LT. rewrite -omo_write_op_length in LT.
      rewrite -omo_write_op_length {1}(_: length omol4 = S (length omol4 - 1)); [|lia].
      repeat iExists _. iFrame "Ml4◯ el4✓eVl4". rewrite eVl4EV. done.
    - iPureIntro. split_and!; try done; [solve_lat|]. lia.
    - done.
    - iExists _. iFrame "Tnode4 li4↦ₗγl4".
    - rewrite Nat.sub_add; [|lia].
      iExists V4. iSplit; [|done]. do 5 iExists _. iExists 0.
      iFrame "keyv↪γ GNγkeyv Hγkg4◯". iSplit; [|done].
      iApply (mono_list_idx_own_get with "GL4'◯"). rewrite lookup_app_1_eq. done. }

  iDestruct (big_sepS_delete_2 with "[Res BIGGlvl1] Hnodes4") as "Hnodes4".
  { repeat iExists _. iFrame "Tsn1 HMsn1 Res BIGGlvl1".
    iPureIntro. split_and!; try done. rewrite !list_lookup_fmap H0Glvl1. done. }

  iAssert (GenLinkPrevInv γkg1 (length GL4) 0 li4 (λ li', ShadowedBy γr li' li4))%I with "[-]" as "#SBli4".
  { repeat iExists _. iFrame "GL4'◯ Hγkg4◯". iSplit; last iSplit; last iSplit.
    { rewrite lookup_app_1_eq. done. } { done. } { done. }
    iDestruct (big_sepL_lookup with "SBGL4") as "H"; [exact LASTGL4|].
    iDestruct "H" as (???) "(%EQ & links● & BIG)". inversion EQ. subst γgl st. clear EQ.
    iDestruct (mono_list_auth_own_pown_agree with "links● Hγgl4") as %[_ ->].
    iDestruct (big_sepL_lookup with "BIG") as "H"; [by rewrite last_lookup' in LASTlink4; exact LASTlink4|].
    iDestruct "H" as (????) "(H1 & %H1 & H2 & %H2 & BIG1 & BIG2)".
    iDestruct (mono_list_auth_lb_valid with "GL4● H1") as %[_ PREGL].
    iDestruct (mono_list_idx_own_get with "H1") as "IDX"; [done|].
    iDestruct (mono_list_auth_idx_lookup with "GL4● IDX") as %HGL.
    rewrite lookup_app_1_ne in HGL; [|lia]. rewrite LASTGL4 in HGL. inversion HGL. subst γgl st. clear HGL.
    iDestruct (mono_list_auth_pown_lb_valid with "Hγgl4 H2") as %PRElinks.

    rewrite take_app_length. iApply big_sepL_forall. iIntros (i x Hx).
    apply lookup_lt_Some in Hx as LTi. destruct (decide (i = length GL4 - 1)) as [->|NEQi].
    - rewrite LASTGL4 in Hx. inversion Hx. subst x. clear Hx.
      repeat iExists _. iFrame "Hγgl4". iSplit; [done|].

      iApply big_sepL_forall. iIntros (j y Hy). apply lookup_lt_Some in Hy as LTj.
      destruct (decide (j = length links4 - 1)) as [->|NEQj].
      { rewrite -last_lookup' LASTlink4 in Hy. inversion Hy. subst y. clear Hy. done. }

      iDestruct (big_sepL_lookup _ _ j with "BIG1") as "H".
      { rewrite lookup_take_Some. split; [|lia].
        eapply prefix_lookup_inv; try done.
        rewrite lookup_lt_is_Some. apply lookup_lt_Some in H2. lia. }
      iApply (ShadowedBy_trans with "H el4←eln4").
    - iDestruct (big_sepL_lookup _ _ i with "BIG2") as "H".
      { rewrite lookup_take_Some. split; [|lia].
        have Hx' : GL4' !! i = Some x by rewrite lookup_app_1_ne; [|lia].
        eapply prefix_lookup_inv; try done.
        rewrite lookup_lt_is_Some. apply lookup_lt_Some in H1. lia. }
      iDestruct "H" as (???) "(EQ & Pown & BIG)". repeat iExists _. iFrame "EQ Pown".
      iApply (big_sepL_impl with "BIG"). iModIntro. iIntros (???) "SB".
      iApply (ShadowedBy_trans with "SB el4←eln4"). }

  iDestruct (OmoSnapOmo_get with "Mkeyv●") as "#omok4'◯".
  iDestruct (OmoUB_singleton with "opId✓eVop") as "#UB".
  iDestruct (OmoUB_into_gen _ _ _ _  _ _ _ _ (wr_event (length omok4)) with "Mkeyv● UB") as %UBgen.
  { by rewrite lookup_omo_wr_event omo_append_w_write_op omo_write_op_length lookup_app_1_eq. }

  iAssert (PerKeyOmoInv γkn γr γgn kN4)%I with "[HkN4 SBGL4 HBLomok4 Hγkg4 GL4● Mkeyv●]" as "HkN4".
  { rewrite -{2}(insert_delete kN4 keyv (γkeyv,γskeyv)); [|done].
    iApply big_sepM_insert; [by rewrite lookup_delete|]. iFrame "HkN4".
    subst GL4' stlistk4'. repeat iExists _. iFrame "keyv↪γ GNγkeyv GL4●".
    rewrite fmap_app /=. iFrame "Mkeyv●".

    iSplit; last iSplitR "HBLomok4".
    - iPureIntro. rewrite omo_append_w_length app_length /=. split; [done|]. lia.
    - iApply big_sepL_snoc. iFrame "SBGL4". repeat iExists _. iFrame "Hγkg4". iSplit; [done|].
      iApply big_sepL_singleton. iFrame "SBli4".
    - iApply (HbLinks_append_w with "HBLomok4 []").
      do 5 iExists _. iExists 0,_. iFrame "GL4'◯ Hγkg4◯". iSplit; last iSplit; last iSplit.
      + rewrite EQlenGL4 lookup_app_1_eq. done.
      + repeat iExists _. iFrame "Tsn1 eln4✓eVln4 HMnode4". rewrite eVln4EV. iSplit; [|done].
        repeat iExists _. iFrame "HMsn1".
      + iFrame "OPγsn1".
      + simpl. iFrame "opId⊒p4 opId⊒eln4 EInvHbli4". }

  iMod ("Hclose" with "[Hγr4 Hγp4 Hγgn4 Hγkn4 HLP4 Hnodes4 HkN4]") as "_".
  { repeat iExists _. iFrame "Hγg Hγr4 Hγp4 Hγgn4 Hγkn4 HLP4 Hnodes4 HkN4 HLnode4 TNG4".
    iPureIntro. done. }

   iModIntro. wp_pures. rewrite shift_0. wp_bind (!ᵃᶜ _)%E.

  (* Inv access *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn5 γr5 γp5 γgn5 lb5 ub5 ML5 kN5) "(%nodes5 & %LP5 & %LPN5 & %NG5 & Hγg' & Hγr5 & Hγkn5 & Hγp5 & Hγgn5 &
    HkN5 & Hnodes5 & HLP5 & HLnode5 & #TNG5 & (%VALdom5 & %VALLP5 & %SubLPN5NG5 & %LPl5 & %LTlb5ub5))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn5 γr5 γp5 γgn5 lb5 ub5 ML5. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr5 Tsn1") as %γsn1nodes5.
  iDestruct (big_sepS_delete with "Hnodes5") as "[H Hnodes5]"; [exact γsn1nodes5|].
  iDestruct "H" as (??????) "(#T & #HM & _ & Res & BIGGlvl1)".
  iDestruct (NodeTracked'_agree_1 with "Tsn1 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMsn1 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  iDestruct (big_sepL_lookup_acc with "BIGGlvl1") as "[H BIGGlvl1]"; [exact H0Glvl1|]. simpl.
  iDestruct "H" as (El5 omol5 mol5 Vb5) "(Ml5● & omol5↦ & Hγw1● & #Linkl5 & Lastl5)".
  rewrite decide_True; [|lia]. rewrite shift_0.

  wp_apply (append_only_loc_acquire_read with "[$Ml5● $⊒Ml3 $omol5↦ $⊒V4]"); [solve_ndisj|].
  iIntros (el5 genl5 vl5 Vl5 V5 eVl5 eVln5)
    "(Pures & Ml5● & _ & #UBl5 & #el5✓eVl5 & _ & #el5=eln5 & #⊒V5 & #⊒Ml5@V5 & omol5↦)".
  iDestruct "Pures" as %(Eqgenl5 & eVl5EV & LeV4Vl5V5 & eVln5EV & eVln5SYNC).

  (* Close the invariant *)
  iDestruct ("BIGGlvl1" with "[Ml5● omol5↦ Lastl5 Hγw1●]") as "BIGGlvl1".
  { repeat iExists _. rewrite shift_0. iFrame "Ml5● omol5↦".
    rewrite omo_insert_r_write_op decide_True; [|lia]. iFrame "Hγw1● Lastl5 Linkl5". }
  iDestruct (big_sepS_delete_2 with "[Res BIGGlvl1] Hnodes5") as "Hnodes5".
  { repeat iExists _. iFrame "Tsn1 HMsn1 Res BIGGlvl1". iPureIntro. split_and!; try done.
    rewrite !list_lookup_fmap H0Glvl1. done. }
  iMod ("Hclose" with "[Hγr5 Hγkn5 Hγp5 Hγgn5 HkN5 HLP5 HLnode5 Hnodes5]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  iModIntro. wp_let. wp_if.
  iCombine "SL↦ SL₁↦" as "SL↦". rewrite -own_loc_na_vec_cons.
  (* Call `skiplist_find` for physical deletion *)
  wp_apply (skiplist_find_spec N with "⊒V0 [] keyv↪γ Hγg [$PL↦ $SL↦]"); try done. 1,2: lia.
  { repeat iExists _. iFrame "Hγg keyv↪γ SInv Tγh Iγh HMl ⊒Mh0 ⊒Vkl ⊒M". done. }
  iIntros (b6 ? pv6 sv6 ???????????) "(_ & _ & PL↦ & SL↦ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pures)".
  iDestruct "Pures" as %(LENpv6 & LENsv6 & _).

  iClear "#". wp_let. wp_let. wp_op.
  wp_apply (wp_delete with "[$PL↦ †PL]"); [solve_ndisj|simpl;lia|..].
  { iLeft. rewrite LENpv6 (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
  iIntros "_". wp_seq. wp_op.
  wp_apply (wp_delete with "[$SL↦ †SL]"); [solve_ndisj|simpl;lia|..].
  { iLeft. rewrite LENsv6 (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
  iIntros "_". wp_pures. by iApply "HΦ".
Qed.

End Skiplist_delete.
