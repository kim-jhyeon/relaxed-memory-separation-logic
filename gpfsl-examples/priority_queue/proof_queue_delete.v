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

Section proof_queue_delete.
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

Lemma queue_delete_spec :
  queue_find_spec' →
  queue_delete_upper_level_spec' →
  queue_delete_spec'.
Proof.
  intros queue_find_spec queue_delete_upper_level_spec.
  rewrite /queue_delete_spec'. intros. rename n into n1.
  iIntros "(#Hγg & #SeenKey & [%γl1 #Tn1] & #HMn1 & #SeenMark) HΦ".
  iPoseProof "SeenKey" as (??????? γkeyv γskeyv γh Vkl)
    "(Hγg' & keyv↪γ & ⊒M & SInv & Tγh & Iγh & HMl & ⊒Mh0 & ⊒Vkl & %CONDkeyv)".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".
  iDestruct "HMn1" as (genk1 Vkn1 Glvl1 nxt1) "[HMn1 ⊒Vkn1]".

  iDestruct (view_at_intro with "SeenMark") as (V0) "[⊒V0 SeenMark@V0]".

  wp_lam. wp_pure _. wp_apply wp_new; [done|lia|done|].
  iIntros (PL) "([†PL|%] & PL↦ & _)"; [|lia].
  wp_let. wp_pure _. wp_apply wp_new; [done|lia|done|].
  iIntros (SL) "([†SL|%] & SL↦ & _)"; [|lia].
  wp_pures. rewrite shift_0. wp_bind (! _)%E.

  (* Inv access: non-atomically read key value of `n1` *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn1 γr1 γp1 γgn1 lb1 ub1 ML1 kN1) "(%nodes1 & %LP1 & %LPN1 & %NG1 & Hγg' & Hγr1 & Hγkn1 & Hγp1 & Hγgn1 &
    HkN1 & Hnodes1 & HLP1 & HLnode1 & #TNG1 & (%VALdom1 & %VALLP1 & %SubLPN1NG1 & %LPl1 & %LTlb1ub1))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn1 γr1 γp1 γgn1 lb1 ub1 ML1. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr1 Tn1") as %γl1nodes1.
  iDestruct (big_sepS_elem_of_acc with "Hnodes1") as "[H Hnodes1]"; [exact γl1nodes1|].
  iDestruct "H" as (??????) "(#T & #HM & Pures & Res & NMI & BIG)".
  iDestruct (NodeTracked'_agree_1 with "Tn1 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMn1 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  iDestruct (NodeResource_dup with "Res") as "[Res Res']".
  iDestruct (view_at_elim with "⊒Vkn1 Res'") as "H".
  iDestruct "H" as "(_ & _ & _ & (%q1 & n1↦ & n1₁↦ & n1₂↦))".
  wp_read.

  (* Close the invariant *)
  iDestruct ("Hnodes1" with "[Pures Res NMI BIG]") as "Hnodes1".
  { repeat iExists _. iFrame "Tn1 HMn1 Pures Res NMI BIG". }
  iMod ("Hclose" with "[Hγr1 Hγkn1 Hγp1 Hγgn1 HkN1 HLP1 HLnode1 Hnodes1]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  iModIntro. wp_let.

  (* Call `queue_find` *)
  wp_apply (queue_find_spec N with "⊒V0 SeenKey keyv↪γ Hγg [$PL↦ $SL↦]"); try done. 1,2: lia.
  { iPureIntro. rewrite repeat_length. lia. }

  iIntros (b1 V1 pvl1 svl1 gen1 lidx1 γkg1 γgl1 GL1 links1 p1 li1 Vk1) "H".
  iDestruct "H" as "(#⊒V1 & #SeenKey@V1 & PL↦ & SL↦ & #GNγkeyv & #GL1◯ & #links1◯ & #OPli1 & #li1∈ESet & #⊒li1p1@V1 &
    _ & #BIGpvl1 & #BIGsvl1 & (%LENpvl1 & %LENsvl1 & %LeV0Vk1V1 & %HGL1gen1 & %li1links1))".

  iAssert (@{V1} OmoEview γkeyv M)%I with "[-]" as "#⊒M@V1".
  { iDestruct "SeenKey@V1" as (???????????) "(Hγg' & keyv↪γ' & ⊒M@V1 & _)".
    rewrite !view_at_objective_iff.
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname.
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iFrame "⊒M@V1". }

  destruct b1; last first.
  { (* `queue_find` failed to find the element. Finish operation *)
    wp_if. wp_let. wp_op.
    wp_apply (wp_delete with "[$PL↦ †PL]"); [solve_ndisj|simpl;lia|..].
    { iLeft. rewrite LENpvl1 (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
    iIntros "_". wp_seq. wp_op.
    wp_apply (wp_delete with "[$SL↦ †SL]"); [solve_ndisj|simpl;lia|..].
    { iLeft. rewrite LENsvl1 (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
    iIntros "_". wp_pures. by iApply "HΦ". }

  (* `find` returned true. Now check if we got the desired node or not *)
  wp_pures. rewrite shift_0.
  destruct svl1 as [|sv1 svl1]. { simpl in LENsvl1. lia. }
  rewrite own_loc_na_vec_cons. iDestruct "SL↦" as "[SL↦ SL₁↦]".
  wp_read.

  iDestruct "BIGsvl1" as "[H BIGsvl1]".
  iDestruct "H" as (sn1 keyv1 Glvl1' γl1' genk1' Vkn1') "((-> & _ & %Hγl1 & %LeVkn1V1 & <- & ->) &
    [%nxt1' HMsn1] & [%γsn1 Tsn1] & ⊒Msn1)".
  destruct (decide (sn1 = n1)) as [<-|NEQsn1n1]; last first.
  { (* We found a different node. Just finish the operation *)
    wp_pures. rewrite bool_decide_false; last first.
    { unfold not. intros EQ. inversion EQ. subst sn1. done. }
    wp_let. wp_op.
    wp_apply (wp_delete with "[$PL↦ †PL]"); [solve_ndisj|simpl;lia|..].
    { iLeft. rewrite LENpvl1 (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
    iIntros "_". wp_seq. wp_op.

    iAssert (SL ↦∗ (#sn1 :: svl1))%I with "[SL↦ SL₁↦]" as "SL↦".
    { rewrite own_loc_na_vec_cons. iFrame. }

    wp_apply (wp_delete with "[$SL↦ †SL]"); [solve_ndisj|lia|..].
    { iLeft. rewrite LENsvl1 (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
    iIntros "_". wp_pures. by iApply "HΦ". }

  (* We found an element. Now we try logical deletion from the uppermost level *)
  iDestruct (meta_agree with "HMn1 HMsn1") as %EQ.
  inversion EQ. subst genk1 Vkn1' Glvl1' nxt1'. clear EQ. iClear "HMn1".
  wp_pures. rewrite bool_decide_true; [|done]. wp_pures.
  rewrite -[Z.to_nat 2]/(2%nat). wp_bind (! _)%E.

  (* Inv access to get non-atomic points to *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn2 γr2 γp2 γgn2 lb2 ub2 ML2 kN2) "(%nodes2 & %LP2 & %LPN2 & %NG2 & Hγg' & Hγr2 & Hγkn2 & Hγp2 & Hγgn2 &
    HkN2 & Hnodes2 & HLP2 & HLnode2 & #TNG2 & (%VALdom2 & %VALLP2 & %SubLPN2NG2 & %LPl2 & %LTlb2ub2))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn2 γr2 γp2 γgn2 lb2 ub2 ML2. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tsn1") as %γsn1nodes2.
  iDestruct (big_sepS_elem_of_acc with "Hnodes2") as "[H Hnodes2]"; [exact γsn1nodes2|].
  iDestruct "H" as (??????) "(#T & #HM & Pures & RESsn1 & NMI & BIG)".
  iDestruct (NodeTracked'_agree_1 with "Tsn1 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMsn1 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  iDestruct (NodeResource_dup with "RESsn1") as "[RESsn1 RESsn1']".
  iDestruct ("Hnodes2" with "[Pures BIG RESsn1' NMI]") as "Hnodes2".
  { repeat iExists _. iFrame "Tsn1 HMsn1 Pures RESsn1' BIG NMI". }

  iDestruct (view_at_mono_2 _ V1 with "RESsn1") as "RESsn1"; [solve_lat|].
  iDestruct (NodeResource_dup with "RESsn1") as "RESsn1".
  iDestruct (view_at_elim with "⊒V1 RESsn1") as "[RESsn1 RESsn1']".
  iDestruct "RESsn1'" as "(_ & _ & #⊒Glvl1 & (%q2 & _ & sn1₁↦ & sn1₂↦))". wp_read.

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 Hγgn2 HkN2 HLP2 HLnode2 Hnodes2]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  (* Perform logical deletion on all upper levels except for bottom level *)
  iModIntro. wp_let.
  destruct (decide (sn1 = l)) as [->|NEQsn1l].
  { iDestruct "HMl" as (??) "HMl".
    iDestruct (meta_agree with "HMsn1 HMl") as %EQmeta.
    inversion EQmeta. lia. }
  wp_apply (queue_delete_upper_level_spec N with "⊒V1 Hγg SInv Tsn1 HMsn1 RESsn1"); [done|lia|done|].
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
  iDestruct "H" as (??????) "(#T & #HM & (%Glvl1γsn1 & %LElenGlvl1 & %EQlenGlvl1 &
    %VALkeyv & %CONDkeyvlb) & Res & NMI & BIG)".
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
  iDestruct ("Hnodes3" with "[Res BIG NMI]") as "Hnodes3".
  { repeat iExists _. iFrame "Tsn1 HMsn1 Res BIG NMI". iPureIntro. split_and!; try done; try lia.
    rewrite !list_lookup_fmap H0Glvl1. done. }
  iMod ("Hclose" with "[Hγr3 Hγkn3 Hγp3 Hγgn3 HkN3 HLP3 HLnode3 Hnodes3]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  (* Prepare loop on `queue_delete_bottom_level` *)
  iModIntro. wp_op. wp_let. clear eVln3EV eVln3SYNC. iClear "el3=eln3 UBl3".
  iLöb as "IH" forall (genl3 el3 omol3 eVl3 node3 tval3 Vm3 Eqgenl3 eVl3EV) "el3✓eVl3 Linkl3".
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read.
  wp_pures. rewrite shift_0. wp_bind (casʳᵉˡ(_,_,_))%E.

  (* Now perform logical deletion on the bottom level *)
  (* Inv access *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn4 γr4 γp4 γgn4 lb4 ub4 ML4 kN4) "(%nodes4 & %LP4 & %LPN4 & %NG4 & Hγg' & Hγr4 & Hγkn4 & Hγp4 & Hγgn4 &
    HkN4 & Hnodes4 & HLP4 & HLnode4 & #TNG4 & (%VALdom4 & %VALLP4 & %SubLPN4NG4 & %LPl4 & %LTlb4ub4))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn4 γr4 γp4 γgn4 lb4 ub4 ML4. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr4 Tsn1") as %γsn1nodes4.
  iDestruct (big_sepS_delete with "Hnodes4") as "[H Hnodes4]"; [exact γsn1nodes4|].
  iDestruct "H" as (??????) "(#T & #HM & _ & Res & NMI & BIGGlvl1)".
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
    iDestruct (big_sepS_delete_2 with "[Res BIGGlvl1 NMI] Hnodes4") as "Hnodes4".
    { repeat iExists _. iFrame "Tsn1 HMsn1 Res BIGGlvl1 NMI".
      iPureIntro. split_and!; try done; try lia. rewrite !list_lookup_fmap H0Glvl1. done. }
    iMod ("Hclose" with "[Hγr4 Hγkn4 Hγp4 Hγgn4 HkN4 HLP4 HLnode4 Hnodes4]") as "_".
    { repeat iExists _. iFrame "∗#%". done. }

    iModIntro. wp_pures. rewrite shift_0. wp_bind (!ʳˡˣ _)%E.

    (* Perform tag check *)
    (* Inv access *)
    iInv "SInv" as ">H" "Hclose".
    iDestruct "H" as (γkn5 γr5 γp5 γgn5 lb5 ub5 ML5 kN5) "(%nodes5 & %LP5 & %LPN5 & %NG5 & Hγg' & Hγr5 & Hγkn5 & Hγp5 & Hγgn5 &
      HkN5 & Hnodes5 & HLP5 & HLnode5 & #TNG5 & (%VALdom5 & %VALLP5 & %SubLPN5NG5 & %LPl5 & %LTlb5ub5))".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn5 γr5 γp5 γgn5 lb5 ub5 ML5. clear EQgname. iClear "Hγg'".

    iDestruct (ReachableInv_NodeTracked' with "Hγr5 Tsn1") as %γsn1nodes5.
    iDestruct (big_sepS_delete with "Hnodes5") as "[H Hnodes5]"; [exact γsn1nodes5|].
    iDestruct "H" as (??????) "(#T & #HM & _ & Res & NMI & BIGGlvl1)".
    iDestruct (NodeTracked'_agree_1 with "Tsn1 T") as %<-. iClear "T".
    iDestruct (meta_agree with "HMsn1 HM") as %EQmeta. inversion EQmeta.
    subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

    iDestruct (big_sepL_lookup_acc with "BIGGlvl1") as "[H BIGGlvl1]"; [exact H0Glvl1|]. simpl.
    iDestruct "H" as (El5 omol5 mol5 Vb5) "(Ml5● & omol5↦ & Hγw1● & #Linkl5 & Lastl5)".
    rewrite decide_True; [|lia]. rewrite shift_0.

    wp_apply (append_only_loc_relaxed_read with "[$Ml5● $⊒Ml3 $omol5↦ $⊒V4]"); [solve_ndisj|].
    iIntros (el5 genl5 vl5 Vl5 V5 eVl5 eVln5)
      "(Pures & Ml5● & _ & #UBl5 & #el5✓eVl5 & _ & #el5=eln5 & #⊒V5 & _ & #⊒Ml5@V5 & omol5↦)".
    iDestruct "Pures" as %(Eqgenl5 & eVl5EV & LeV4V5 & eVln5EV & eVln5SYNC).

    iDestruct (big_sepL_lookup with "Linkl5") as "H"; [exact Eqgenl5|].
    iDestruct "H" as (? node5 tval5 Vm5 keyv5 Vk5 Glvl5) "(el5✓eVl5' & [%eVl5EV' %CASEtval5] & _ & _ & HMnode5 & Tnode5 &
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
      iDestruct (big_sepS_delete_2 with "[Res BIGGlvl1 NMI] Hnodes5") as "Hnodes5".
      { repeat iExists _. iFrame "Tsn1 HMsn1 Res BIGGlvl1 NMI".
        iPureIntro. split_and!; try done; try lia. rewrite !list_lookup_fmap H0Glvl1. done. }
      iMod ("Hclose" with "[Hγr5 Hγkn5 Hγp5 Hγgn5 HkN5 HLP5 HLnode5 Hnodes5]") as "_".
      { repeat iExists _. iFrame "∗#%". done. }

      iModIntro. wp_let. wp_if. wp_pure _. wp_pure _. wp_if.
      by iApply ("IH" $! genl5 el5 omol5 eVl5 node5 0%Z Vm5
        with "[] [] HΦ †PL †SL n1↦ n1₁↦ n1₂↦ PL↦ SL↦ SL₁↦ sn1₁↦ sn1₂↦ el5✓eVl5 Linkl5"). }

    (* We got tagged link. *)
    iClear "IH". simpl. iDestruct "LTBOel5" as (Vkd5) "[LTBOel5 %LeVkd5Vm5]".

    (* Close the invariant *)
    iDestruct ("BIGGlvl1" with "[Ml5● omol5↦ Hγw1● Lastl5]") as "BIGGlvl1".
    { repeat iExists _. rewrite shift_0. iFrame "Ml5● omol5↦".
      rewrite omo_insert_r_write_op decide_True; [|lia].
      iFrame "Hγw1● Lastl5 Linkl5". }
    iDestruct (big_sepS_delete_2 with "[Res BIGGlvl1 NMI] Hnodes5") as "Hnodes5".
    { repeat iExists _. iFrame "Tsn1 HMsn1 Res BIGGlvl1 NMI".
      iPureIntro. split_and!; try done; try lia. rewrite !list_lookup_fmap H0Glvl1. done. }

    iMod ("Hclose" with "[-HΦ †PL †SL PL↦ SL↦ SL₁↦ sn1₁↦ sn1₂↦]") as "_".
    { repeat iExists _. iFrame "Hγg Hγr5 Hγkn5 Hγp5 Hγgn5 Hnodes5 HLP5 HLnode5 TNG5 HkN5". done. }

    iModIntro. iClear "#". wp_let. wp_if. wp_pure _. wp_pure _. wp_if. wp_let. wp_op.
    wp_apply (wp_delete with "[$PL↦ †PL]"); [solve_ndisj|simpl;lia|..].
    { iLeft. rewrite LENpvl1 (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
    iIntros "_". wp_seq. wp_op. iCombine "SL↦ SL₁↦" as "SL↦". rewrite -own_loc_na_vec_cons.
    wp_apply (wp_delete with "[$SL↦ †SL]"); [solve_ndisj|simpl;lia|..].
    { iLeft. simpl. rewrite LENsvl1 (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
    iIntros "_". wp_pures. by iApply "HΦ". }

  (* Logical deletion success *)
  iClear "IH". iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "Vw4" as (Vw4 (Eqmol4 & Homol4 & eVln4EV & eVln4SYNC & LeVl4Vw4 & NEqVl4Vw4 & NLeV4Vl4 & NEqV3V4 & LeV4Vw4)) "_".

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
  iDestruct "H" as (GL4') "[LLILGkeyv %CONDgen1GL4]".
  rewrite decide_True in CONDgen1GL4; [|done]. destruct CONDgen1GL4 as [CONDlenGL4 CONDlastGL4].
  iDestruct "LLILGkeyv" as (??? γgl4 stl4 links4) "(#keyv↪γ' & #GNγkeyv' & GL4●' &
    %LASTGL4 & Hγgl4 & %LASTlinks4 & %AllSamelinks4)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
  iDestruct (OmoGname_agree with "GNγkeyv GNγkeyv'") as %<-. iClear "GNγkeyv'".
  rewrite bool_decide_true in AllSamelinks4; [|lia].
  iDestruct (mono_list_auth_own_agree with "GL4● GL4●'") as %[_ <-].
  iCombine "GL4● GL4●'" as "GL4●".

  iAssert (⌜ gen1 = length GL4 - 2 ∧ 2 ≤ length GL4 ⌝)%I with "[-]" as %[-> CONDlenGL4'].
  { destruct (decide (length GL4 = gen1 + 2)) as [EQlenGL4gen1|NEQlenGL4gen1].
    { iPureIntro. lia. }
    have EQ : gen1 = length GL4 - 1 by lia. subst gen1.

    iDestruct "NMI" as (???????) "(#HMsn1₃ & _ & _ & Hγmw● & _ & _ & #LTBO)".
    iDestruct "SeenMark" as (?????) "(HMsn1₃' & IDXe & e✓eV & ⊒eV)".
    iDestruct (meta_agree with "HMsn1₃ HMsn1₃'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMsn1₃'".
    iDestruct (mono_list_auth_idx_lookup with "Hγmw● IDXe") as %He.

    iEval (rewrite He) in "LTBO".
    iDestruct "LTBO" as (??) "(EINFO & %eVEV & (%&%& LTBO & _))".
    iDestruct (OmoEinfo_agree with "e✓eV EINFO") as %<-. iClear "EINFO".
    iEval (rewrite Nat.sub_add; [|lia]) in "LTBO".

    iDestruct "LTBO" as (??????) "(keyv↪γ' & GNγkeyv' & IDX & links◯ & %Hi)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iDestruct (OmoGname_agree with "GNγkeyv GNγkeyv'") as %<-. iClear "GNγkeyv'".
    iDestruct (mono_list_auth_idx_lookup with "GL4● IDX") as %Hlookup.
    apply lookup_lt_Some in Hlookup. lia. }

  (* Get information from the link that we just read in CAS *)
  iDestruct (big_sepL_lookup with "Linkl4") as "H"; [exact Eqgenl4|].
  iDestruct "H" as (???? keyv3 Vk3 Glvl3) "(el4✓eVl4' & [%eVl4EV' _] & _ & _ & HMnode3 & Tnode3 &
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
  iDestruct (mono_list_auth_idx_lookup with "GL4● IDXGL4") as %pLASTGL4.

  iAssert (⌜ ∃ Vk4', γgl = γgl4 ∧ stl4 = (false, Vk4') ∧ Vk4' ⊑ V0 ⌝)%I
    with "[-]" as %(Vk4' & -> & -> & LeVk4'V0).
  { iDestruct "NMI" as (???????) "(HMsn1₃ & _ & _ & Hγmw● & _ & _ & #LTBO)".
    iDestruct "SeenMark@V0" as (?????) "(HMsn1₃' & IDXe & e✓eV & ⊒eV@V0)".
    iEval (rewrite view_at_objective_iff) in "HMsn1₃' IDXe e✓eV".
    iDestruct (meta_agree with "HMsn1₃ HMsn1₃'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMsn1₃'".

    iDestruct (mono_list_auth_idx_lookup with "Hγmw● IDXe") as %He.
    iEval (rewrite He) in "LTBO".
    iDestruct "LTBO" as (??) "(EINFO & %eVEV & (%&%& LTBO & %LeVVm))".
    iDestruct (OmoEinfo_agree with "e✓eV EINFO") as %<-. iClear "EINFO".
    iEval (rewrite eVEV /= view_at_unfold monPred_at_in) in "⊒eV@V0".
    iDestruct "⊒eV@V0" as %LeVmV0.

    iDestruct "LTBO" as (??????) "(keyv↪γ' & GNγkeyv' & IDX & _)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iDestruct (OmoGname_agree with "GNγkeyv GNγkeyv'") as %<-. iClear "GNγkeyv'".

    iDestruct (mono_list_auth_idx_lookup with "GL4● IDX") as %LASTGL4'.
    rewrite (_: length GL4 - 2 + 1 = length GL4 - 1) in LASTGL4'; [|lia].
    rewrite -last_lookup' LASTGL4 in LASTGL4'. inversion LASTGL4'. subst γgl0 stl4. clear LASTGL4'.

    iAssert (⌜ γgl = γgl4 ⌝)%I with "[-]" as %->.
    { rewrite last_lookup' in LASTGL4.
      iDestruct (big_sepL_lookup with "SBGL4") as "H"; [exact LASTGL4|].
      iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st. clear EQ.
      iEval (rewrite decide_True; [|split; [done|lia]]) in "Cond".
      iDestruct "Cond" as (?) "#IDX'".
      iDestruct (mono_list_auth_idx_lookup with "GL4● IDX'") as %Hlookup.
      rewrite (_: length GL4 - 1 - 1 = length GL4 - 2) in Hlookup; [|lia].
      rewrite pLASTGL4 in Hlookup. inversion Hlookup. subst γgl V5. done. }

    iPureIntro. eexists. split_and!; try done. solve_lat. }

  rewrite last_lookup' in LASTGL4.
  iAssert (⌜ i4 = length links4 - 1 ⌝)%I with "[-]" as %->.
  { iDestruct (mono_list_idx_own_get with "links4''◯") as "IDXi4"; [exact Hi4|].
    iDestruct (mono_list_auth_idx_lookup with "Hγgl4 IDXi4") as %links4i4.
    apply lookup_lt_Some in links4i4 as LTi4.
    destruct (decide (i4 = length links4 - 1)) as [->|NEQi4]; [done|].

    iDestruct (big_sepL_lookup with "SBGL4") as "H"; [exact pLASTGL4|].
    iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl st. clear EQ.
    iDestruct "Cond" as (?) "[Hγgl4' #BIGSB]".
    iDestruct (mono_list_auth_own_agree with "Hγgl4 Hγgl4'") as %[_ <-].
    rewrite last_lookup' in LASTlinks4.
    iDestruct (big_sepL_lookup with "BIGSB") as "[GInvSB _]"; [exact LASTlinks4|].
    iDestruct (big_sepL_lookup with "BIGSB") as "[GInvSB' _]"; [exact links4i4|].

    by iDestruct (GenLinkPrevInv_agree with "GInvSB GInvSB'") as %[_ <-]. }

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

  set li4 := Link γsn1 (length El4).
  set nlinks4 := links4 ++ [li4].

  (* Update ghost resources *)
  iAssert (|==> ⎡ mono_list_auth_own γgl4 (1/2)%Qp nlinks4 ⎤ ∗ GenLink_ShadowedBy γr γgn γkg1 GL4 keyv)%I
    with "[Hγgl4 SBGL4]" as ">[Hγgl4 SBGL4]".
  { iDestruct (big_sepL_lookup_acc with "SBGL4") as "[H SBGL4]"; [exact pLASTGL4|].
    iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl st. clear EQ.
    iDestruct "Cond" as (?) "[Hγgl4' #BIGlinks4]".
    iDestruct (mono_list_auth_own_agree with "Hγgl4 Hγgl4'") as %[_ <-].
    iCombine "Hγgl4 Hγgl4'" as "Hγgl4".

    iMod (mono_list_auth_own_update nlinks4 with "Hγgl4") as "[[Hγgl4 Hγgl4'] #nlinks4◯]".
    { by apply prefix_app_r. }

    iAssert (GenLinkPrevInv γkg1 (length GL4 - 2) (length links4) li4 (λ li', ShadowedBy γr li' li4))%I with "[-]" as "#SBli4".
    { rewrite last_lookup' in LASTlinks4.
      iDestruct (big_sepL_lookup with "BIGlinks4") as "[GInv _]"; [exact LASTlinks4|].
      iDestruct "GInv" as (GL ?? links) "(GL◯ & %HGL & links◯ & %Hlinks & BIG1 & BIG2)".
      iDestruct (mono_list_idx_own_get with "GL◯") as "IDX"; [exact HGL|].
      iDestruct (mono_list_idx_agree with "IDXGL4 IDX") as %[<- <-]%pair_inj. iClear "IDX".
      apply lookup_lt_Some in HGL as LT1. apply lookup_lt_Some in Hlinks as LT2.

      repeat iExists _. iFrame "nlinks4◯ GL◯". iSplitR; [done|].
      iSplitR. { iPureIntro. rewrite lookup_app_1_eq. done. } iSplit.
      - iEval (rewrite take_app_length). iApply big_sepL_forall.
        iIntros (i li Hi). apply lookup_lt_Some in Hi as LTi.

        destruct (decide (i = length links4 - 1)) as [->|NEQi].
        + rewrite LASTlinks4 in Hi. inversion Hi. subst li. clear Hi.
          iFrame "el4←eln4".
        + iAssert (ShadowedBy γr li (Link γsn1 el4))%I with "[-]" as "#li←el4".
          { have [li' Hi'] : is_Some (links !! i) by rewrite lookup_lt_is_Some; lia.
            iDestruct (mono_list_idx_own_get i with "nlinks4◯") as "IDX1".
            { rewrite lookup_app_l; [done|]. lia. }
            iDestruct (mono_list_idx_own_get with "links◯") as "IDX2"; [exact Hi'|].
            iDestruct (mono_list_idx_agree with "IDX1 IDX2") as %<-. iClear "IDX1 IDX2".

            iDestruct (big_sepL_lookup _ _ i with "BIG1") as "$".
            rewrite lookup_take_Some. split; [done|]. lia. }

          iApply (ShadowedBy_trans with "li←el4 el4←eln4").
      - iApply big_sepL_forall. iIntros (i x Hi).
        iDestruct (big_sepL_lookup with "BIG2") as "H"; [exact Hi|].
        iDestruct "H" as (???) "(H1 & H2 & BIG)".
        repeat iExists _. iFrame "H1 H2". iClear "H1 H2".

        iApply big_sepL_forall. iIntros (j li Hj).
        iDestruct (big_sepL_lookup with "BIG") as "li←el4"; [exact Hj|].
        iApply (ShadowedBy_trans with "li←el4 el4←eln4"). }

    iDestruct ("SBGL4" with "[Hγgl4']") as "SBGL4".
    { repeat iExists _. iSplitR; [done|]. simpl.
      iExists _. iFrame "Hγgl4'". iApply big_sepL_snoc. iFrame "BIGlinks4 SBli4".

      repeat iExists _. iFrame "Tsn1". iSplitR. { repeat iExists _. iFrame "HMsn1". }
      iEval (rewrite decide_True; [|lia]). iIntros (i LTi).
      destruct (decide (i = length links4 - 1)) as [->|NEQi].
      - iDestruct (mono_list_idx_own_get (length links4 - 1) with "nlinks4◯") as "IDX".
        { rewrite last_lookup' in LASTlinks4. rewrite lookup_app_l; [done|]. lia. }
        iExists _. iFrame "IDX". iPureIntro. done.
      - rewrite last_lookup' in LASTlinks4.
        iDestruct (big_sepL_lookup with "BIGlinks4") as "[_ H]"; [exact LASTlinks4|].
        iDestruct "H" as (??) "(T & HM & H)".
        iDestruct (NodeTracked'_agree_1 with "Tsn1 T") as %<-. iClear "T".
        iAssert (⌜ keyvi = keyv ⌝)%I with "[-]" as %->; [|iClear "HM"].
        { iDestruct "HM" as (????) "HM".
          iDestruct (meta_agree with "HMsn1 HM") as %EQ. inversion EQ. done. }

        iEval (rewrite decide_True; [|lia]) in "H".
        iDestruct ("H" $! i with "[]") as (li) "[IDX %EQ]"; [iPureIntro; lia|].
        iExists _. iFrame "IDX". iPureIntro. done. }

    iModIntro. iFrame "Hγgl4 SBGL4". }

  iDestruct (mono_list_lb_own_get with "GL4●") as "#GL4◯".
  iMod (mono_list_auth_own_update (omo_write_op omol4') with "Hγw1●") as "[[Hγw1● Hγw1●'] #Hγw1◯]".
  { rewrite Homol4 omo_append_w_write_op. by apply prefix_app_r. }

  iDestruct (view_at_mono_2 _ Vw4 with "EInv⊒el4") as "EInv⊒el4'"; [solve_lat|].
  iDestruct (view_at_mono_2 _ Vw4 with "⊒el4@Vl4") as "⊒el4@Vw4"; [solve_lat|].
  iMod (LastLinkInLastGen_update' _ keyv _ keyv3
    with "HkN4 Hγkn4 el4✓eVl4 Tsn1 [] el4←eln4 ⊒el4@Vw4 [] [] LLILGel4 EInv⊒el4'") as "H".
  { lia. } { lia. } 2: lia. 2: { rewrite eVl4EV. done. }
  2: { iExists _. iFrame "Tsn1". repeat iExists _. iFrame "HMsn1". } { done. }
  { repeat iExists _. iFrame "HMsn1". } { iFrame "HMnode4". }
  iDestruct "H" as "(HkN4 & Hγkn4 & LLILGeln4 & #BIGEInvSeen)".

  iAssert ([∗ list] keyv'' ∈ Zseq (keyv + 1) (keyv3 - 1),
    ∃ gen V, LinkTrackedByOMO γkn γsn1 (length El4) keyv'' gen (false, V) ∗ ⌜ V ⊑ Vw4 ⌝)%I
      with "[-]" as "#LTBOeln4".
  { iApply (big_sepL_impl with "LLILGeln4"). iModIntro. iIntros (idx k Hk) "H".
    iDestruct "H" as (GL) "[H %LASTGLst]".
    rewrite decide_False in LASTGLst; [|by apply lookup_Zseq_Some in Hk as [? ?]; lia].
    des. iDestruct (LastLInkInLastGen_LinkTrackedByOMO with "H") as "H"; [done|].
    iExists _,_. iFrame "H". iPureIntro. solve_lat. }

  iDestruct "GL4●" as "[GL4● GL4●']".
  iDestruct (mono_list_lb_own_get with "Hγgl4") as "#nlinks4◯".
  iDestruct ("HLP4" with "[LLILGeln4 GL4●' Hγgl4 Hγw1●' PBnode4 sn1↪γp]") as "HLP4".
  { iIntros (? Hnode'). rewrite Hnode4 in Hnode'. inversion Hnode'. subst node'. clear Hnode'.
    repeat iExists _. iFrame "Tsn1 Tnode4 eln4✓eVln4 Hγw1●' PBnode4 HMnode4".
    rewrite eVln4EV Homol4 omo_append_w_write_op !last_snoc. iSplit; [done|]. simpl. iFrame "sn1↪γp".
    iSplit; [done|]. iSplit; [done|]. iSplit; last iSplit.
    { repeat iExists _. iFrame "HMsn1". iPureIntro. rewrite list_lookup_fmap H0Glvl1. done. } { done. }
    rewrite (_: Zseq keyv (keyv3 - 1) = keyv :: Zseq (keyv + 1) (keyv3 - 1)); last first.
    { rewrite (Zseq_split keyv keyv (keyv3 - 1)); try lia.
      rewrite {1}/Zseq (_: Z.to_nat (keyv - keyv + 1) = 1); [|lia]. done. }
    simpl. iSplitR "LLILGeln4".
    - iExists GL4. iSplitL; last first.
      { iPureIntro. rewrite decide_True; [|lia].
        split; [done|]. split; [lia|].
        eexists. rewrite fmap_last last_lookup' LASTGL4. split; [done|].
        clear -LeVk4'V0 LeV0Vk1V1 LeV1V2 LeV2V3 LeV3V4 LeV4Vw4. solve_lat. }
      repeat iExists _. iFrame "keyv↪γ GNγkeyv GL4●' Hγgl4".
      iPureIntro. split_and!.
      + rewrite last_lookup' LASTGL4. done.
      + rewrite last_snoc. done.
      + rewrite bool_decide_true; [|lia].
        rewrite Forall_app Forall_singleton. done.
    - iApply (big_sepL_impl with "LLILGeln4"). iModIntro. iIntros (i keyv'' Hi) "H".
      iDestruct "H" as (GL) "[LLILGk %Pure]". iExists _. iFrame "LLILGk". iPureIntro.
      apply lookup_Zseq_Some in Hi. rewrite decide_False; [|lia].
      rewrite decide_False in Pure; [|lia]. des. exists V. split; [done|]. solve_lat. }

  destruct (decide (Link γsn1 el4 = li4)) as [EQli4|NEQli4].
  { inversion EQli4. subst el4.
    iDestruct (OmoEinfo_agree with "el4✓eVl4 eln4✓eVln4") as %<-.
    rewrite eVln4EV in eVl4EV. inversion eVl4EV. }

  iAssert (@{Vw4} EdgeSetInvSeen γkn γr γgn li4 keyv)%I with "[-]" as "#EInvSeenli4".
  { iDestruct "EInv⊒el4'" as (??????) "(EINFO & %EV & T & HM1 & HM2 & BIG)".
    iEval (rewrite view_at_objective_iff) in "EINFO T HM1 HM2".
    iDestruct (OmoEinfo_agree with "el4✓eVl4 EINFO") as %<-. iClear "EINFO".
    rewrite eVl4EV in EV. inversion EV. subst node'' tval. clear EV.
    iDestruct (NodeTracked'_agree_1 with "Tsn1 T") as %<-. iClear "T".

    iAssert (⌜ keyv0 = keyv ⌝)%I with "[-]" as %->; [|iClear "HM1"].
    { iDestruct "HM1" as (????) "HM1".
      iDestruct (meta_agree with "HMsn1 HM1") as %EQ.
      inversion EQ. done. }

    iAssert (⌜ keyv' = keyv3 ⌝)%I with "[-]" as %->; [|iClear "HM2"].
    { iDestruct "HMnode3" as (??) "HMnode3".
      iDestruct "HM2" as (????) "HM2".
      iDestruct (meta_agree with "HMnode3 HM2") as %EQ.
      inversion EQ. done. }

    iDestruct (big_sepL_lookup_obj _ _ 0 with "BIG") as "H"; [|iClear "BIG"].
    { rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia]. simpl.
      rewrite (_: 0%nat + keyv = keyv)%Z; [|lia]. done. }

    iDestruct "H" as (??? gen i) "(keyv↪γ' & GNγkeyv' & GInv)".
    iEval (rewrite view_at_objective_iff) in "keyv↪γ' GNγkeyv'".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iDestruct (OmoGname_agree with "GNγkeyv GNγkeyv'") as %<-. iClear "GNγkeyv'".

    iAssert (@{Vw4} GenLinkPrevInv γkg1 (length GL4 - 2) (length links4 - 1)
      (Link γsn1 el4) (λ li', OmoSeenEventS γr γgn (node li') (eid li')))%I
      with "[-]" as "#GInv'".
    { iAssert (GenLinkPrevInv γkg1 (length GL4 - 2) (length links4 - 1)
        (Link γsn1 el4) (λ li', ShadowedBy γr li' (Link γsn1 el4)))%I
        with "[-]" as "#GInv1".
      { iDestruct (big_sepL_lookup with "SBGL4") as "H"; [exact pLASTGL4|].
        iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl st. clear EQ.
        iDestruct "Cond" as (links) "[links● BIG]".

        iDestruct (mono_list_idx_own_get (length links4 - 1) with "nlinks4◯") as "IDX".
        { rewrite last_lookup' in LASTlinks4. rewrite lookup_app_l; [done|].
          apply lookup_lt_Some in LASTlinks4 as LT. lia. }
        iDestruct (mono_list_auth_idx_lookup with "links● IDX") as %Hlookup.
        iDestruct (big_sepL_lookup with "BIG") as "[$ _]". done. }

      iDestruct "GInv" as (GL γgl st links) "(GL◯ & %GLgen & links◯ & %linksi & BIG1 & BIG2)".
      iEval (rewrite view_at_objective_iff) in "GL◯ links◯".
      iDestruct (mono_list_idx_own_get with "GL◯") as "IDXgen"; [exact GLgen|].
      iDestruct (mono_list_auth_idx_lookup with "GL4● IDXgen") as %GL4gen.

      destruct (decide (st.1 = false ∧ gen ≠ 0)) as [[EQst NZgen]|CONDstgen].
      - iAssert (GenLinkPrevInv γkg1 (gen - 1) i (Link γsn1 el4) (λ li', ShadowedBy γr li' (Link γsn1 el4)))%I
          with "[-]" as "#GInv2".
        { iAssert (⌜ ∃ Vst, GL4 !! (gen - 1) = Some (γgl, (true, Vst)) ⌝)%I with "[-]" as %[Vst GL4pgen].
          { iDestruct (big_sepL_lookup with "SBGL4") as "H"; [exact GL4gen|].
            iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
            iEval (rewrite decide_True; [|done]) in "Cond".
            iDestruct "Cond" as (?) "#IDX".
            iDestruct (mono_list_auth_idx_lookup with "GL4● IDX") as %Hlookup.
            iPureIntro. eexists. done. }

          iDestruct (big_sepL_lookup with "SBGL4") as "H"; [exact GL4pgen|].
          iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
          iDestruct "Cond" as (links') "[links'● BIG]".
          iDestruct (mono_list_idx_own_get with "links◯") as "IDXi"; [exact linksi|].
          iDestruct (mono_list_auth_idx_lookup with "links'● IDXi") as %links'i.
          iDestruct (big_sepL_lookup with "BIG") as "[$ _]". done. }

        iDestruct (GenLinkPrevInv_agree with "GInv1 GInv2") as %[EQ <-].
        have EQ' : gen = length GL4 - 1 by lia. subst gen. clear EQ.
        rewrite LASTGL4 in GL4gen. inversion GL4gen. subst γgl st. clear GL4gen.
        have [x GLpgen] : is_Some (GL !! (length GL4 - 2)).
        { rewrite lookup_lt_is_Some. apply lookup_lt_Some in GLgen as LT. lia. }
        iDestruct (mono_list_idx_own_get with "GL◯") as "IDX"; [exact GLpgen|].
        iDestruct (mono_list_idx_agree with "IDXGL4 IDX") as %<-. iClear "IDX".

        repeat iExists _. iFrame "GL◯ links◯ BIG1". iSplitR; [done|]. iSplitR; [done|].
        iEval (rewrite big_sepL_forall). iIntros (i x Hi).
        rewrite lookup_take_Some in Hi. destruct Hi as [Hi LTi].

        iDestruct (big_sepL_lookup_obj _ _ i with "BIG2") as "$".
        rewrite lookup_take_Some. split; [done|]. lia.
      - iAssert (GenLinkPrevInv γkg1 gen i (Link γsn1 el4) (λ li', ShadowedBy γr li' (Link γsn1 el4)))%I
          with "[-]" as "#GInv2".
        { iDestruct (big_sepL_lookup with "SBGL4") as "H"; [exact GL4gen|].
          iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st0. clear EQ.
          iEval (rewrite decide_False; [|done]) in "Cond".
          iDestruct "Cond" as (links') "[links'● BIG]".
          iDestruct (mono_list_idx_own_get with "links◯") as "IDXi"; [exact linksi|].
          iDestruct (mono_list_auth_idx_lookup with "links'● IDXi") as %links'i.
          iDestruct (big_sepL_lookup with "BIG") as "[$ _]". done. }

        iDestruct (GenLinkPrevInv_agree with "GInv1 GInv2") as %[<- <-].
        repeat iExists _. iFrame "GL◯ links◯ BIG1 BIG2".
        iPureIntro. done. }

    iClear "GInv". iRename "GInv'" into "GInv". clear gen i.
    iExists _,_,_,(length GL4 - 2),(length links4). iFrame "keyv↪γ GNγkeyv".

    iDestruct "GInv" as (GL γgl st links) "(GL◯ & %HGL & links◯ & %Hlinks & BIG1 & BIG2)".
    iEval (rewrite view_at_objective_iff) in "GL◯ links◯".
    iDestruct (mono_list_idx_own_get with "GL◯") as "IDX"; [exact HGL|].
    iDestruct (mono_list_idx_agree with "IDXGL4 IDX") as %[<- <-]%pair_inj. iClear "IDX".

    repeat iExists _. iFrame "GL◯ nlinks4◯ BIG2". iSplitR; [done|].
    iSplitR. { iPureIntro. rewrite lookup_app_1_eq. done. }

    iEval (rewrite big_sepL_forall). iIntros (i li Hi).
    rewrite lookup_take_Some in Hi. destruct Hi as [Hi LTi].
    rewrite lookup_app_l in Hi; [|lia].
    destruct (decide (i = length links4 - 1)) as [->|NEQi].
    - rewrite -last_lookup' LASTlinks4 in Hi. inversion Hi. subst li. clear Hi.
      iFrame "⊒el4@Vw4".
    - have [li' Hi'] : is_Some (links !! i).
      { rewrite lookup_lt_is_Some.
        apply lookup_lt_Some in Hlinks. lia. }
      iDestruct (mono_list_idx_own_get i with "nlinks4◯") as "IDX1".
      { rewrite lookup_app_l; [done|]. lia. }
      iDestruct (mono_list_idx_own_get with "links◯") as "IDX2"; [exact Hi'|].
      iDestruct (mono_list_idx_agree with "IDX1 IDX2") as %<-. iClear "IDX1 IDX2".

      iDestruct (big_sepL_lookup_obj _ _ i with "BIG1") as "$".
      rewrite lookup_take_Some. split; [done|]. lia. }

  iAssert (@{Vw4} EdgeSetInv γr γgn li4 (EdgeSetInvSeen γkn γr γgn li4))%I with "[-]" as "#EInvli4".
  { repeat iExists _. iFrame "eln4✓eVln4 Tsn1". rewrite eVln4EV. iSplit; [done|].
    iSplitR; last iSplitR.
    - repeat iExists _. iFrame "HMsn1". done.
    - iDestruct "HMnode3" as (??) "HM". repeat iExists _. iFrame "HM". done.
    - rewrite (_: Zseq keyv (keyv3 - 1) = keyv :: Zseq (keyv + 1) (keyv3 - 1)); last first.
      { rewrite (Zseq_split keyv keyv (keyv3 - 1)); try lia.
        rewrite {1}/Zseq (_: Z.to_nat (keyv - keyv + 1) = 1); [|lia]. done. }
      simpl. iFrame "EInvSeenli4 BIGEInvSeen". }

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
    iSplit; last iSplitR; last iSplit; last iSplit; last iSplit; last iSplit.
    - iPureIntro. split; [done|]. by right.
    - apply lookup_lt_Some in Eqgenl4 as LT. rewrite -omo_write_op_length in LT.
      rewrite -omo_write_op_length {1}(_: length omol4 = S (length omol4 - 1)); [|lia].
      repeat iExists _. iFrame "Ml4◯ el4✓eVl4". rewrite eVl4EV. done.
    - iDestruct "SeenMark@V0" as (?????) "(HMsn1₃ & IDXe & e✓eV & ⊒eV@V0)".
      iEval (rewrite view_at_objective_iff) in "HMsn1₃ IDXe e✓eV".
      iEval (rewrite view_at_unfold monPred_at_in) in "⊒eV@V0".
      iDestruct "⊒eV@V0" as %LeeVV0.

      simpl. repeat iExists _. iFrame "HMsn1₃ IDXe e✓eV".
      iPureIntro. clear -LeeVV0 LeV0Vk1V1 LeV1V2 LeV2V3 LeV3V4 LeV4Vw4. solve_lat.
    - iPureIntro. split_and!; try done; [solve_lat|]. lia.
    - done.
    - iExists _. iFrame "Tnode4 li4↦ₗγl4".
    - iEval (rewrite bool_decide_true; [|lia]).
      iExists Vk4. iSplitL; [|iPureIntro; solve_lat].
      iExists _,_,_,_,_,(length links4). iFrame "keyv↪γ GNγkeyv IDXGL4 nlinks4◯".
      iPureIntro. rewrite lookup_app_1_eq. done. }

  iDestruct (big_sepS_delete_2 with "[Res BIGGlvl1 NMI] Hnodes4") as "Hnodes4".
  { repeat iExists _. iFrame "Tsn1 HMsn1 Res BIGGlvl1 NMI".
    iPureIntro. split_and!; try done; try lia. rewrite !list_lookup_fmap H0Glvl1. done. }

  iAssert (PerKeyOmoInv γkn γr γgn kN4 lb)%I with "[HkN4 SBGL4 HBLomok4 GL4● Mkeyv●]" as "HkN4".
  { iEval (rewrite -(insert_delete kN4 keyv (γkeyv,γskeyv)); [|done]).
    iApply big_sepM_insert; [by rewrite lookup_delete|]. iFrame "HkN4".
    repeat iExists _. iFrame "keyv↪γ GNγkeyv GL4● Mkeyv● SBGL4 HBLomok4". done. }

  iMod ("Hclose" with "[Hγr4 Hγp4 Hγgn4 Hγkn4 HLP4 Hnodes4 HkN4]") as "_".
  { repeat iExists _. iFrame "Hγg Hγr4 Hγp4 Hγgn4 Hγkn4 HLP4 Hnodes4 HkN4 HLnode4 TNG4".
    iPureIntro. done. }

   iModIntro. wp_pures. rewrite shift_0. wp_bind (!ʳˡˣ _)%E.

  (* Inv access *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn5 γr5 γp5 γgn5 lb5 ub5 ML5 kN5) "(%nodes5 & %LP5 & %LPN5 & %NG5 & Hγg' & Hγr5 & Hγkn5 & Hγp5 & Hγgn5 &
    HkN5 & Hnodes5 & HLP5 & HLnode5 & #TNG5 & (%VALdom5 & %VALLP5 & %SubLPN5NG5 & %LPl5 & %LTlb5ub5))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn5 γr5 γp5 γgn5 lb5 ub5 ML5. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr5 Tsn1") as %γsn1nodes5.
  iDestruct (big_sepS_delete with "Hnodes5") as "[H Hnodes5]"; [exact γsn1nodes5|].
  iDestruct "H" as (??????) "(#T & #HM & _ & Res & NMI & BIGGlvl1)".
  iDestruct (NodeTracked'_agree_1 with "Tsn1 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMsn1 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  iDestruct (big_sepL_lookup_acc with "BIGGlvl1") as "[H BIGGlvl1]"; [exact H0Glvl1|]. simpl.
  iDestruct "H" as (El5 omol5 mol5 Vb5) "(Ml5● & omol5↦ & Hγw1● & #Linkl5 & Lastl5)".
  rewrite decide_True; [|lia]. rewrite shift_0.

  wp_apply (append_only_loc_relaxed_read with "[$Ml5● $⊒Ml3 $omol5↦ $⊒V4]"); [solve_ndisj|].
  iIntros (el5 genl5 vl5 Vl5 V5 eVl5 eVln5)
    "(Pures & Ml5● & _ & #UBl5 & #el5✓eVl5 & _ & #el5=eln5 & #⊒V5 & _ & #⊒Ml5@V5 & omol5↦)".
  iDestruct "Pures" as %(Eqgenl5 & eVl5EV & LeV4V5 & eVln5EV & eVln5SYNC).

  (* Close the invariant *)
  iDestruct ("BIGGlvl1" with "[Ml5● omol5↦ Lastl5 Hγw1●]") as "BIGGlvl1".
  { repeat iExists _. rewrite shift_0. iFrame "Ml5● omol5↦".
    rewrite omo_insert_r_write_op decide_True; [|lia]. iFrame "Hγw1● Lastl5 Linkl5". }
  iDestruct (big_sepS_delete_2 with "[Res BIGGlvl1 NMI] Hnodes5") as "Hnodes5".
  { repeat iExists _. iFrame "Tsn1 HMsn1 Res BIGGlvl1 NMI". iPureIntro. split_and!; try done; try lia.
    rewrite !list_lookup_fmap H0Glvl1. done. }
  iMod ("Hclose" with "[Hγr5 Hγkn5 Hγp5 Hγgn5 HkN5 HLP5 HLnode5 Hnodes5]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  iModIntro. wp_let. wp_if.
  iCombine "SL↦ SL₁↦" as "SL↦". rewrite -own_loc_na_vec_cons.
  (* Call `queue_find` for physical deletion *)
  wp_apply (queue_find_spec N with "⊒V0 SeenKey keyv↪γ Hγg [$PL↦ $SL↦]"); try done. 1,2: lia.
  iIntros (b6 ? pv6 sv6 ?????????) "(_ & _ & PL↦ & SL↦ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pures)".
  iDestruct "Pures" as %(LENpv6 & LENsv6 & _).

  iClear "#". wp_let. wp_let. wp_op.
  wp_apply (wp_delete with "[$PL↦ †PL]"); [solve_ndisj|simpl;lia|..].
  { iLeft. rewrite LENpv6 (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
  iIntros "_". wp_seq. wp_op.
  wp_apply (wp_delete with "[$SL↦ †SL]"); [solve_ndisj|simpl;lia|..].
  { iLeft. rewrite LENsv6 (_: Z.to_nat (Z.of_nat ML + 1) = (ML + 1)); [|lia]. done. }
  iIntros "_". wp_pures. by iApply "HΦ".
Qed.

End proof_queue_delete.
