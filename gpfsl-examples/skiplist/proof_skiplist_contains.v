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

Section Skiplist_contains.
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

Lemma skiplist_contains_spec :
  skiplist_contains_spec' code_skiplist.skiplist_contains Key SeenKey MaxLevel.
Proof.
  intros N DISJ l tid γg V0 M keyv ML0.
  iIntros "#⊒V0 #SeenKey #MaxLevel" (Φ) "AU".
  iDestruct (view_at_intro_incl with "SeenKey ⊒V0") as (V0') "(⊒V0' & %LeV0V0' & SeenKey@V0')".
  iPoseProof "SeenKey@V0'" as (γkn γr γp γgn lb ub ML γkeyv γskeyv γh Vkl)
    "(Hγg@V0' & keyv↪γ@V0' & ⊒M@V0' & SInv@V0' & Tγh@V0' & Iγh@V0' & HMl@V0' & ⊒Mh0@V0' & ⊒Vkl@V0' & %CONDkeyv)".
  iDestruct (view_at_elim with "⊒V0' Hγg@V0'") as "Hγg". iClear "Hγg@V0'".
  iDestruct (view_at_elim with "⊒V0' SInv@V0'") as "SInv". iClear "SInv@V0'".
  iDestruct (view_at_elim with "⊒V0' Tγh@V0'") as "Tγh". iClear "Tγh@V0'".
  iDestruct (view_at_elim with "⊒V0' Iγh@V0'") as "Iγh". iClear "Iγh@V0'".
  iDestruct (view_at_elim with "⊒V0' HMl@V0'") as "HMl". iClear "HMl@V0'".
  iDestruct (view_at_elim with "⊒V0' keyv↪γ@V0'") as "keyv↪γ". iClear "keyv↪γ@V0'".

  iDestruct "MaxLevel" as (??????) "Hγg'".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".

  wp_lam. wp_apply wp_new; [done|lia|done|].
  iIntros (lc) "([†lc|%] & lc↦ & _)"; [|lia].
  rewrite !own_loc_na_vec_cons shift_lblock_assoc /=.
  iDestruct "lc↦" as "(lc↦ & lc₁↦ & lc₂↦ & _)". wp_let.

  wp_pures. rewrite shift_0. wp_write.

  (* Prepare loop invariant for `skiplist_contains_level` *)
  iDestruct (view_at_elim with "⊒V0' ⊒M@V0'") as "⊒M".
  iAssert (∃ lvl, FindLoopInv1' γr γgn keyv γkeyv l lc M lvl ML V0' ∧ ⌜ lvl = ML ⌝)%I
    with "[lc↦ lc₁↦ lc₂↦]" as (lvl) "[LInv %EQlvl]".
  { iExists ML. iSplit; [|done]. iExists (repeat #☠ (ML + 1)),(repeat #☠ (ML + 1)).
    repeat iExists _. iFrame "⊒V0' lc↦". iSplitL "lc₁↦"; [iExists _;iFrame|].
    iSplitL "lc₂↦"; [iExists _;iFrame|]. iSplit; [done|].
    rewrite /FindLoopInv1Inner (_: ML - ML = 0); [|lia]. rewrite !take_0 /=.
    rewrite repeat_length. iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
    rewrite /FindLoopInv1InnerCase decide_True; [|lia]. done. }
  rewrite (_: LitInt (Z.of_nat ML) = LitInt (Z.of_nat lvl)); [|by subst lvl].
  have LElvl : lvl ≤ ML by lia. clear EQlvl.

  iLöb as "IH1" forall (lvl LElvl).
  iDestruct "LInv" as (pvl1 svl1 pn1 V1) "(lc↦ & lc₁↦ & lc₂↦ & #⊒V1 & %LeV0'V1 & LInvInner)".
  iDestruct "LInvInner" as "([%LENpvl1 %LENsvl1] & #BIGpvl1 & #BIGsvl1 & #CASElvl)".

  wp_pures. rewrite bool_decide_false; [|lia].
  wp_pures. rewrite shift_0. wp_read.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (! _)%E.

  (* Inv access to get non-atomic points-to resource *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn1 γr1 γp1 γgn1 lb1 ub1 ML1 kN1) "(%nodes1 & %LP1 & %LPN1 & %NG1 & Hγg' & Hγr1 & Hγkn1 & Hγp1 & Hγgn1 &
    HkN1 & Hnodes1 & HLP1 & HLnode1 & #TNG1 & (%VALdom1 & %VALLP1 & %SubLPN1NG1 & %LPl1 & %LTlb1ub1))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn1 γr1 γp1 γgn1 lb1 ub1 ML1. clear EQgname. iClear "Hγg'".

  iAssert (∃ γlpn1, NodeTracked' γr γgn γlpn1 pn1)%I with "[]" as (γlpn1) "#Tpn1".
  { rewrite /FindLoopInv1InnerCase. destruct (decide (lvl = ML)) as [->|NEQlvl].
    - iDestruct "CASElvl" as %->. iExists _. iFrame "Tγh".
    - iDestruct "CASElvl" as "[CASElvl %HSlvl]". iDestruct "CASElvl" as (???????) "[(%CASElvl' & %LTlvllvl' & _) _]".
      have Hlvl' : pvl1 !! lvl' = Some #pn1 by des; [done|]; subst lvl'.
      apply lookup_lt_Some in Hlvl' as LTlvl'.
      iDestruct (big_sepL_lookup _ _ (length pvl1 - lvl' - 1)  with "BIGpvl1") as "H".
      { rewrite lookup_take_Some. split; [|lia].
        rewrite reverse_lookup_Some. split; [|lia].
        rewrite (_: length pvl1 - S (length pvl1 - lvl' - 1) = lvl'); [|lia]. done. }
      iDestruct "H" as (?????) "([%EQ _] & _ & [%γlpn1 #Tpn1] & _)".
      inversion EQ. subst node'. clear EQ. iExists _. iFrame "Tpn1". }

  iDestruct (ReachableInv_NodeTracked' with "Hγr1 Tpn1") as %γpn1nodes1.
  iDestruct (big_sepS_elem_of_acc with "Hnodes1") as "[H Hnodes1]"; [exact γpn1nodes1|].
  iDestruct "H" as (? genkpn1 keyvpn1 Vkpn1 Glvlpn1 nxtpn1)
    "(T & #HMpn1 & (%Hγlpn1 & %LeLENGlvlpn1 & %EQLENGlvlpn1) & Res & BIGGlvlpn1)".
  iDestruct (NodeTracked'_agree_1 with "Tpn1 T") as %<-. iClear "T".
  iDestruct (NodeResource_dup with "Res") as "[Res Res']".

  iAssert (⌜ Vkpn1 ⊑ V1 ⌝)%I with "[]" as %LeVkpn1V1.
  { rewrite /FindLoopInv1InnerCase. destruct (decide (lvl = ML)) as [->|NEQlvl].
    - iDestruct "CASElvl" as %->.
      iDestruct "HMl" as (??) "HMl".
      iDestruct (meta_agree with "HMpn1 HMl") as %EQmeta. inversion EQmeta.
      subst genkpn1 keyvpn1 Vkpn1 Glvl nxt. clear EQmeta.
      iDestruct (view_at_unfold with "⊒Vkl@V0'") as "H".
      rewrite monPred_at_in. iDestruct "H" as %?. iPureIntro. solve_lat.
    - iDestruct "CASElvl" as "[CASElvl %HSlvl]". iDestruct "CASElvl" as (???????) "[(%CASElvl' & %LTlvllvl' & _) _]".
      have Hlvl' : pvl1 !! lvl' = Some #pn1 by des; [done|]; subst lvl'.
      apply lookup_lt_Some in Hlvl' as LTlvl'.
      iDestruct (big_sepL_lookup _ _ (length pvl1 - lvl' - 1)  with "BIGpvl1") as "H".
      { rewrite lookup_take_Some. split; [|lia].
        rewrite reverse_lookup_Some. split; [|lia].
        rewrite (_: length pvl1 - S (length pvl1 - lvl' - 1) = lvl'); [|lia]. done. }
      iDestruct "H" as (?????) "((%EQ & _ & _ & %LeVk'V1) & (%&%& HMpn1') & _ & _)".
      inversion EQ. subst node'. clear EQ.
      iDestruct (meta_agree with "HMpn1 HMpn1'") as %EQmeta. inversion EQmeta.
      subst genk' keyv' Vk' Glvl'0 nxt'. clear EQmeta. done. }

  iDestruct (view_at_mono_2 _ V1 with "Res'") as "Res'"; [done|].
  iDestruct (view_at_elim with "⊒V1 Res'") as "(_ & _ & (%q1 & _ & pn1₁↦ & _))".
  wp_read.

  (* Close the invariant *)
  iDestruct ("Hnodes1" with "[Res BIGGlvlpn1]") as "Hnodes1".
  { repeat iExists _. iFrame "Tpn1 HMpn1 BIGGlvlpn1 Res". done. }
  iMod ("Hclose" with "[Hγr1 Hγkn1 Hγp1 Hγgn1 HkN1 HLP1 HLnode1 Hnodes1]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  iModIntro. wp_pures.
  rewrite (_: Z.to_nat (Z.of_nat lvl) = lvl); [|lia]. wp_bind (!ᵃᶜ _)%E.

  (* Inv access for atomic read *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn2 γr2 γp2 γgn2 lb2 ub2 ML2 kN2) "(%nodes2 & %LP2 & %LPN2 & %NG2 & Hγg' & Hγr2 & Hγkn2 & Hγp2 & Hγgn2 &
    HkN2 & Hnodes2 & HLP2 & HLnode2 & #TNG2 & (%VALdom2 & %VALLP2 & %SubLPN2NG2 & %LPl2 & %LTlb2ub2))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn2 γr2 γp2 γgn2 lb2 ub2 ML2. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tpn1") as %γpn1nodes2.
  iDestruct (big_sepS_elem_of_acc with "Hnodes2") as "[H Hnodes2]"; [exact γpn1nodes2|].
  iDestruct "H" as (??????) "(T & HM & _ & Res & BIGGlvlpn1)".
  iDestruct (NodeTracked'_agree_1 with "Tpn1 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMpn1 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  iAssert (⌜ is_Some (Glvlpn1 !! lvl) ⌝)%I with "[-]" as %[[[γl2 γsl2] γw2] HGlvlpn1lvl].
  { rewrite lookup_lt_is_Some /FindLoopInv1InnerCase.
    destruct (decide (lvl = ML)) as [->|NEQlvl].
    - iDestruct "CASElvl" as %->.
      iDestruct "HMl" as (??) "HMl".
      iDestruct (meta_agree with "HMpn1 HMl") as %EQmeta. inversion EQmeta.
      subst genkpn1 keyvpn1 Vkpn1 Glvlpn1 nxtpn1. clear EQmeta.
      rewrite decide_True in EQLENGlvlpn1; [|lia]. rewrite EQLENGlvlpn1.
      iPureIntro. lia.
    - iDestruct "CASElvl" as "[CASElvl %HSlvl]".
      iDestruct "CASElvl" as (???????) "((%CASElvl' & _ & %LTlvl' & _) & (%&%&%&%& HMpn1') & _)".
      iDestruct (meta_agree with "HMpn1 HMpn1'") as %EQmeta. inversion EQmeta.
      subst genk' keyv' Vk' Glvl' nxt'. clear EQmeta. iClear "HMpn1'".
      apply lookup_lt_Some in LTlvl'. rewrite !fmap_length in LTlvl'.
      iPureIntro. lia. }

  iDestruct (big_sepL_lookup_acc with "BIGGlvlpn1") as "[H BIGGlvlpn1]"; [exact HGlvlpn1lvl|]. simpl.
  iDestruct "H" as (El2 omol2 mol2 Vb2) "(Ml2● & omol2↦ & Hγw2● & #Linkl2 & Hlvl)".
  iDestruct (mono_list_lb_own_get with "Hγw2●") as "#Hγw2◯".

  (* Update OmoEview before acquire read *)
  iAssert (OmoEview γl2 {[ 0 ]})%I with "[-]" as "#⊒Ml20".
  { rewrite /FindLoopInv1InnerCase. destruct (decide (lvl = ML)) as [->|NEQlvl].
    - iDestruct "CASElvl" as %->. iDestruct "HMl" as (??) "HMl".
      iDestruct (meta_agree with "HMpn1 HMl") as %EQmeta. inversion EQmeta.
      subst genkpn1 keyvpn1 Vkpn1 Glvlpn1 nxtpn1. clear EQmeta.
      iDestruct (view_at_unfold with "⊒Vkl@V0'") as "H".
      rewrite monPred_at_in. iDestruct "H" as %LeVklV0'.

      iDestruct (view_at_mono_2 _ V1 with "Res") as "Res"; [solve_lat|].
      iDestruct (view_at_elim with "⊒V1 Res") as "(_ & BIG & _)".
      iDestruct (big_sepL_lookup with "BIG") as "H"; [exact HGlvlpn1lvl|]. done.
    - iDestruct "CASElvl" as "[CASElvl %HSlvl]".
      iDestruct (big_sepL_lookup _ _ (length pvl1 - lvl - 2) with "BIGpvl1") as "H".
      { rewrite lookup_take_Some. split; [|lia].
        rewrite reverse_lookup_Some. split; [|lia].
        rewrite (_: length pvl1 - S (length pvl1 - lvl - 2) = lvl + 1); [|lia]. done. }
      iDestruct "H" as (?????) "((%EQ & _ & %Hγl2 & %LeVk'V1) & (%&%& HMpn1') & _)".
      inversion EQ. subst node'. clear EQ.
      iDestruct (meta_agree with "HMpn1 HMpn1'") as %EQmeta. inversion EQmeta.
      subst genk' keyv' Vk' Glvl' nxt'. clear EQmeta. iClear "HMpn1'".

      iDestruct (view_at_mono_2 _ V1 with "Res") as "Res"; [solve_lat|].
      iDestruct (view_at_elim with "⊒V1 Res") as "(_ & BIG & _)".
      iDestruct (big_sepL_lookup with "BIG") as "H"; [exact HGlvlpn1lvl|]. done. }

  have keyvkN2 : keyv ∈ dom kN2 by apply VALdom2; lia.
  rewrite elem_of_dom in keyvkN2. destruct keyvkN2 as [x Hx].
  iDestruct (big_sepM_lookup_acc with "HkN2") as "[H HkN2]"; [exact Hx|].
  iDestruct "H" as (?? Ek2 omok2 ? GL2) "([-> %EQlenGL2] & GN & keyv↪γ' & Mkeyv● & H)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
  iDestruct (OmoEview_update with "Mkeyv● ⊒M ⊒Ml20") as (Ml2) "(Mkeyv● & #⊒Ml2 & M⊢Ml2 & %SubMl20Ml2)".
  iMod (HbIncluded_into_persist with "M⊢Ml2") as "#M⊢Ml2".
  iDestruct ("HkN2" with "[GN H Mkeyv●]") as "HkN2".
  { repeat iExists _. iFrame. iFrame "keyv↪γ". done. } clear Hx γkg.
  iDestruct (OmoSnapOmo_get with "Ml2●") as "#Ml2◯".

  wp_apply (append_only_loc_acquire_read with "[$Ml2● $⊒Ml2 $omol2↦ $⊒V1]"); [solve_ndisj|].
  iIntros (el2 genl2 vl2 Vl2 V2 eVl2 eVln2)
    "(Pures & Ml2● & _ & #UBl2 & #el2✓eVl2 & _ & #el2=eln2 & #⊒V2 & #⊒Ml2'@V2 & omol2↦)".
  iDestruct "Pures" as %(Eqgenl2 & eVl2EV & LeV1Vl2V2 & eVln2EV & eVln2SYNC).

  iAssert (⌜ (keyvpn1 < keyv)%Z ⌝)%I with "[]" as %LTkeyvpn1keyv.
  { rewrite /FindLoopInv1InnerCase. destruct (decide (lvl = ML)) as [->|NEQlvl].
    - iDestruct "CASElvl" as %->. iDestruct "HMl" as (??) "HMl".
      iDestruct (meta_agree with "HMpn1 HMl") as %EQmeta. inversion EQmeta.
      subst genkpn1 keyvpn1 Vkpn1 Glvlpn1 nxtpn1. clear EQmeta. iPureIntro. lia.
    - iDestruct "CASElvl" as "[CASElvl %Hpvl1Slvl]".
      iDestruct (big_sepL_lookup _ _ (length pvl1 - lvl - 2) with "BIGpvl1") as "H".
      { rewrite lookup_take_Some. split; [|lia].
        rewrite reverse_lookup_Some. split; [|lia].
        rewrite (_: length pvl1 - S (length pvl1 - lvl - 2) = lvl + 1); [|lia]. done. }
      iDestruct "H" as (?????) "((%EQ & %LT & _) & (%&%& HMpn1') & _)".
      inversion EQ. subst node'. clear EQ.
      iDestruct (meta_agree with "HMpn1 HMpn1'") as %EQmeta. inversion EQmeta.
      subst genk' keyv' Vk' Glvl' nxt'. clear EQmeta. iClear "HMpn1'". done. }
  rewrite decide_True; [|lia].

  iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact Eqgenl2|].
  iDestruct "H" as (? node2 tval2 ? keyvnode2 Vknode2 Glvlnode2)
    "(el2✓eVl2' & [%eVl2EV' %Htval2] & _ & HMnode2 & [%γln2 Tnode2] &
      (%LTlvlGlvlnode2 & %LeVknode2Vl2 & %Ltkeyvpn1keyvnode2) & Hlvl')".
  iDestruct (OmoEinfo_agree with "el2✓eVl2 el2✓eVl2'") as %<-. iClear "el2✓eVl2'".
  rewrite eVl2EV in eVl2EV'. inversion eVl2EV'. subst vl2 Vm. clear eVl2EV'.

  iDestruct ("BIGGlvlpn1" with "[Ml2● omol2↦ Hγw2● Hlvl]") as "BIGGlvlpn1".
  { repeat iExists _. iFrame "Ml2● omol2↦". rewrite omo_insert_r_write_op.
    iFrame "Hγw2● Hlvl". rewrite (@decide_True _ (keyvpn1 ≠ ub)); [|lia]. iFrame "Linkl2". }
  iDestruct ("Hnodes2" with "[Res BIGGlvlpn1]") as "Hnodes2".
  { repeat iExists _. iFrame "Tpn1 HMpn1 Res BIGGlvlpn1". done. }

  (* Before closing the invariant, prepare loop invariant for `skiplist_find_inner_level_inner` *)
  iAssert (FindLoopInv2Inner' γr γgn γh γkeyv pvl1 keyv ML lvl V2 pn1 node2 M)%I with "[-]" as "#LInv".
  { repeat iExists _. iSplit; last iSplit; last iSplit; last iSplit; last iSplit.
    { repeat iExists _. iFrame "HMpn1". }
    { iDestruct "HMnode2" as (??) "HMnode2". repeat iExists _. iFrame "HMnode2". }
    { iExists _. iFrame "Tpn1". }
    { iExists _. iFrame "Tnode2". }
    { iPureIntro. split_and!; try done; [solve_lat|solve_lat|].
      rewrite lookup_lt_is_Some. done. }
    destruct (decide (lvl = 0)) as [->|NEQlvl0].
    - rewrite !list_lookup_fmap HGlvlpn1lvl in Hγlpn1. inversion Hγlpn1. subst γlpn1. clear Hγlpn1.
      iPoseProof "Tpn1" as "[Tpn1inner _]".
      iDestruct (OldestPath_get_from_NodeTracked with "Tpn1inner") as (op2) "OPpn1".
      iDestruct "Hlvl'" as "(%LTkeyvpn1keyvnode2 & _ & _ & el2↦ₗnode2 & _)".

      iExists [(Link γl2 el2)],0. rewrite /= /FindLoopInv2Bottom.
      iExists [keyvpn1],(Link γl2 el2),(Link γl2 el2),(Link γl2 el2). repeat iExists _.
      iFrame "el2✓eVl2 Tpn1 OPpn1 el2↦ₗnode2". rewrite eVl2EV.
      iSplit; last iSplit; last iSplit; last iSplit; last iSplit; last iSplit;
      last iSplit; last iSplit; last iSplit; last iSplit.
      + iPureIntro. split_and!; try done.
      + iApply (PathConsistency_get_from_OldestPath with "OPpn1"). done.
      + destruct (decide (ML = 0)) as [->|NEQML].
        * rewrite /FindLoopInv1InnerCase /=. iDestruct "CASElvl" as %->.
          des; subst tval2; [|done].
          iExists 0. repeat iExists _. iFrame "M⊢Ml2 UBl2 el2✓eVl2".
          iSplit; last iSplit. 2: { repeat iExists _. iFrame "HMpn1". }
          -- iPureIntro. split; [by right|]. rewrite eVl2EV !list_lookup_fmap HGlvlpn1lvl.
             split_and!; try done. by eexists.
          -- iDestruct (mono_list_idx_own_get with "Hγw2◯") as "IDX"; [exact Eqgenl2|].
             iExists _. iFrame "IDX".
        * rewrite /FindLoopInv1InnerCase (@decide_False _ (0 = ML)); [|lia]. simpl.
          iDestruct "CASElvl" as "[CASElvl %Hpvl1]".
          rewrite /ObserveAlive.
          iDestruct "CASElvl" as (???????) "((%CASElvl' & %HGlvl'lvl'a & %HGlvl'lvl'b & %EV) & HM & UB & EINFO & IDX)".
          clear Htval2. des.
          -- iExists lvl'. repeat iExists _. iFrame "HM UB EINFO IDX". iPureIntro. split_and!; try done.
             ++ left. split; [done|]. lia.
             ++ by eexists.
          -- subst lvl'. iExists 1. repeat iExists _. iFrame "HM UB EINFO IDX". iPureIntro. split_and!; try done.
             ++ left. split; [done|]. lia.
             ++ by eexists.
      + destruct (decide (ML = 0)) as [->|NEQML].
        * rewrite /FindLoopInv1InnerCase /=. iDestruct "CASElvl" as %->.
          iDestruct (NodeTracked'_agree_2 with "Tγh Tpn1") as %<-. done.
        * rewrite /FindLoopInv1InnerCase decide_False; [|lia].
          iDestruct "CASElvl" as "[CASElvl %Hpvl1]".
          simpl in Hpvl1. iExists _. iFrame "Tpn1". iPureIntro. done.
      + iApply big_sepL_singleton. repeat iExists _. iFrame "Tpn1". iSplit.
        * repeat iExists _. iFrame "HMpn1". iPureIntro.
          rewrite !list_lookup_fmap HGlvlpn1lvl. done.
        * by iDestruct (mono_list_idx_own_get with "Hγw2◯") as "IDX".
      + iApply big_sepL_singleton. repeat iExists _. iFrame "el2✓eVl2".
        rewrite eVl2EV. iPureIntro. split; [done|]. solve_lat.
      + iApply big_sepL_singleton. repeat iExists _. iFrame "M⊢Ml2 UBl2".
      + iPureIntro. intros. destruct i, i'; try done. lia.
      + iApply big_sepL2_singleton. repeat iExists _. iFrame "Tpn1".
        repeat iExists _. iFrame "HMpn1".
      + iIntros (i li li' H1 H2). destruct i; [|done]. inversion H2.
      + rewrite drop_ge; [|simpl;lia]. iApply big_sepL_nil. done.
    - rewrite /FindLoopInv1InnerCase. destruct (decide (lvl = ML)) as [->|NEQlvl].
      + iDestruct "CASElvl" as %->. des; subst tval2; [|done].
        iExists ML. repeat iExists _. iFrame "M⊢Ml2 UBl2 el2✓eVl2". iSplit; last iSplit.
        2: { repeat iExists _. iFrame "HMpn1". }
        * iPureIntro. rewrite !list_lookup_fmap HGlvlpn1lvl. split_and!; try done.
          -- by right.
          -- rewrite eVl2EV. by eexists.
        * iDestruct (mono_list_idx_own_get with "Hγw2◯") as "IDX"; [exact Eqgenl2|].
          iExists _. iFrame "IDX".
      + iDestruct "CASElvl" as "[CASElvl %Hpvl1Slvl]". clear Htval2.
        rewrite /ObserveAlive.
        iDestruct "CASElvl" as (???????) "((%CASElvl' & %HGlvl'lvl'a & %HGlvl'lvl'b & %EV) & HM & UB & EINFO & IDX)".
        des; repeat iExists _; iFrame "HM UB EINFO IDX"; iPureIntro.
        * split_and!; try done; [|by eexists]. left. split; [done|]. lia.
        * split_and!; try done; [|by eexists]. left. subst lvl'. split; [done|]. lia. }

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 Hγgn2 HkN2 HLP2 HLnode2 Hnodes2]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }
  iClear "Hlvl'".

  iModIntro. wp_pures. rewrite -[Z.to_nat 1]/(1%nat).
  iDestruct "lc₁↦" as (v) "lc₁↦". wp_write. clear v.

  (* Prepare a loop invariant *)
  iAssert (FindLoopInv2' γr γgn γh γkeyv pvl1 keyv ML lc lvl V2 M)%I
    with "[lc↦ lc₁↦ lc₂↦]" as "LInv'".
  { repeat iExists _. iFrame. iFrame "⊒V2 LInv". done. }
  iClear "LInv". iRename "LInv'" into "LInv". iLöb as "IH2".

  iDestruct "LInv" as (pn2 cn2 V2') "(lc↦ & lc₁↦ & lc₂↦ & #⊒V2' & #LInv & %LeV2V2')".
  iDestruct "LInv" as (keyvpn2 keyvcn2 Vkpn2 Vkcn2 Glvlpn2 Glvlcn2) "((%genkpn2 & %nxtpn2 & HMpn2) &
    (%genkcn2 & %nxtcn2 & HMcn2) & [%γlpn2 Tpn2] & [%γlcn2 Tcn2] &
    (%LTkeyvpn2keyv & %LEkeyvpn2keyvcn2 & %LeVkpn2V2' & %LeVkcn2V2' &
      %LtLENGlvlpn2lvl & %LtLENGlvlcn2lvl) & LInv)".
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (! _)%E.

  (* Inv access to get non-atomic points-to resource *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn3 γr3 γp3 γgn3 lb3 ub3 ML3 kN3) "(%nodes3 & %LP3 & %LPN3 & %NG3 & Hγg' & Hγr3 & Hγkn3 & Hγp3 & Hγgn3 &
    HkN3 & Hnodes3 & HLP3 & HLnode3 & #TNG3 & (%VALdom3 & %VALLP3 & %SubLPN3NG3 & %LPl3 & %LTlb3ub3))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn3 γr3 γp3 γgn3 lb3 ub3 ML3. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr3 Tcn2") as %γlcn2nodes3.
  iDestruct (big_sepS_elem_of_acc with "Hnodes3") as "[H Hnodes3]"; [exact γlcn2nodes3|].
  iDestruct "H" as (??????) "(T & #HM & (%Hγlcn2 & %LeLENGlvlcn2 & %EQLENGlvlcn2) & Res & BIGGlvlcn2)".
  iDestruct (NodeTracked'_agree_1 with "Tcn2 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMcn2 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  iDestruct (NodeResource_dup with "Res") as "[Res Res']".
  iDestruct (view_at_mono_2 _ V2' with "Res'") as "Res'"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V2' Res'") as "(_ & #⊒nxtcn2 & (%q3 & cn2↦ & cn2₁↦ & _))".
  wp_read.

  (* Close the invariant *)
  iDestruct ("Hnodes3" with "[BIGGlvlcn2 Res]") as "Hnodes3".
  { repeat iExists _. iFrame "Tcn2 HMcn2 Res BIGGlvlcn2". done. }
  iMod ("Hclose" with "[Hγr3 Hγkn3 Hγp3 Hγgn3 HkN3 HLP3 HLnode3 Hnodes3]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  iModIntro. wp_pures. wp_bind (!ᵃᶜ _)%E.
  rewrite (_: Z.to_nat (Z.of_nat lvl) = lvl); [|lia].

  (* Inv access *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn4 γr4 γp4 γgn4 lb4 ub4 ML4 kN4) "(%nodes4 & %LP4 & %LPN4 & %NG4 & Hγg' & Hγr4 & Hγkn4 & Hγp4 & Hγgn4 &
    HkN4 & Hnodes4 & HLP4 & HLnode4 & #TNG4 & (%VALdom4 & %VALLP4 & %SubLPN4NG4 & %LPl4 & %LTlb4ub4))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn4 γr4 γp4 γgn4 lb4 ub4 ML4. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr4 Tcn2") as %γlcn2nodes4.
  iDestruct (big_sepS_elem_of_acc with "Hnodes4") as "[H Hnodes4]"; [exact γlcn2nodes4|].
  iDestruct "H" as (??????) "(T & #HM & _ & Res & BIGGlvlcn2)".
  iDestruct (NodeTracked'_agree_1 with "Tcn2 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMcn2 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  destruct LtLENGlvlcn2lvl as [[[γl4 γsl4] γw4] HGlvlcn2lvl].
  iDestruct (big_sepL_lookup_acc with "BIGGlvlcn2") as "[H BIGGlvlcn2]"; [exact HGlvlcn2lvl|]. simpl.
  iDestruct "H" as (El4 omol4 mol4 Vb4) "(Ml4● & omol4↦ & Hγw4● & #Linkl4 & Lastl4)".
  iDestruct (mono_list_lb_own_get with "Hγw4●") as "#Hγw4◯".
  iDestruct (big_sepL_lookup with "⊒nxtcn2") as "⊒Ml40"; [exact HGlvlcn2lvl|]. simpl.

  (* Update OmoEview before acquire read *)
  have keyvkN4 : keyv ∈ dom kN4 by apply VALdom4; lia.
  rewrite elem_of_dom in keyvkN4. destruct keyvkN4 as [x Hx].
  iDestruct (big_sepM_lookup_acc with "HkN4") as "[H HkN4]"; [exact Hx|].
  iDestruct "H" as (?? Ek4 omok4 ? GL4) "([-> %EQlenGL4] & GN & keyv↪γ' & Mkeyv● & H)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
  iDestruct (OmoEview_update with "Mkeyv● ⊒M ⊒Ml40") as (Ml4) "(Mkeyv● & #⊒Ml4 & M⊢Ml4 & %SubMl4)".
  iMod (HbIncluded_into_persist with "M⊢Ml4") as "#M⊢Ml4".
  iDestruct ("HkN4" with "[GN H Mkeyv●]") as "HkN4".
  { repeat iExists _. iFrame. iFrame "keyv↪γ". done. } clear Hx γkg.

  wp_apply (append_only_loc_acquire_read with "[$Ml4● $omol4↦ $⊒Ml4 $⊒V2']"); [solve_ndisj|].
  iIntros (el4 genl4 vl4 Vl4 V4 eVl4 eVln4)
    "(Pures & Ml4● & _ & #UBl4 & #el4✓eVl4 & _ & #el4=eln4 & #⊒V4 & #⊒Ml4'@V4 & omol4↦)".
  iDestruct "Pures" as %(Eqgenl4 & eVl4EV & LeV2'Vl4V4 & eVln4EV & eVln4SYNC).

  iAssert (∃ oloc4 tval4, ⌜ vl4 = #(oloc4 &ₜ tval4) ∧ (tval4 = 0%Z ∨ (tval4 = 1%Z ∧ keyvcn2 ≠ ub)) ⌝)%I
    with "[]" as (oloc4 tval4) "[-> %Htval4]".
  { destruct (decide (keyvcn2 = ub)) as [->|NEQkeyvcn2].
    - rewrite (@decide_False _ (ub ≠ ub)); [|lia].
      iDestruct "Linkl4" as (?) "[EINFO [%Hwr %EV]]".
      rewrite Hwr in Eqgenl4. destruct genl4; [|done]. inversion Eqgenl4. subst el4. clear Eqgenl4.
      iDestruct (OmoEinfo_agree with "el4✓eVl4 EINFO") as %<-. iClear "EINFO".
      rewrite eVl4EV in EV. inversion EV. subst vl4 Vl4. clear EV.
      iExists _,_. iPureIntro. split; [done|]. by left.
    - rewrite (@decide_True _ (keyvcn2 ≠ ub)); [|lia].
      iDestruct (big_sepL_lookup with "Linkl4") as "H"; [exact Eqgenl4|].
      iDestruct "H" as (???????) "(EINFO & [%EV %Htval4] & _)".
      iDestruct (OmoEinfo_agree with "el4✓eVl4 EINFO") as %<-. iClear "EINFO".
      rewrite eVl4EV in EV. inversion EV. subst vl4 Vm. clear EV.
      iExists _,_. iPureIntro. split; [done|]. clear Htval2.
      des; subst tval; [by left|by right]. }

  (* Before closing the invariant, get some resources for later needs *)
  iDestruct (NodeResource_dup with "Res") as "[Res Res']".
  iDestruct ("BIGGlvlcn2" with "[Ml4● omol4↦ Lastl4 Hγw4●]") as "BIGGlvlcn2".
  { repeat iExists _. iFrame "Ml4● omol4↦". rewrite omo_insert_r_write_op.
    iFrame "Hγw4● Lastl4 Linkl4". }
  iDestruct ("Hnodes4" with "[Res BIGGlvlcn2]") as "Hnodes4".
  { repeat iExists _. iFrame "Tcn2 HMcn2 Res BIGGlvlcn2". done. }

  iDestruct (ReachableInv_NodeTracked' with "Hγr4 Tpn2") as %γlpn2nodes4.
  iDestruct (big_sepS_elem_of_acc with "Hnodes4") as "[H Hnodes4]"; [exact γlpn2nodes4|].
  iDestruct "H" as (??????) "(T & HM & (%Hγlpn2 & %LElenGlvlpn2 & %EQlenGlvlpn2) & Res & BIG)".
  iDestruct (NodeTracked'_agree_1 with "Tpn2 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMpn2 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  iDestruct (NodeResource_dup with "Res") as "[Res Res'']".
  iDestruct ("Hnodes4" with "[Res BIG]") as "Hnodes4".
  { repeat iExists _. iFrame "Tpn2 HMpn2 Res BIG". done. }

  iDestruct "Res'" as "(_ & #⊒Mcn2@Vkcn2 & _)".
  iDestruct "Res''" as "(_ & #⊒Mpn2@Vkpn2 & _)".

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγr4 Hγkn4 Hγp4 Hγgn4 HkN4 HLP4 HLnode4 Hnodes4]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  iModIntro. wp_pures. destruct (decide (tval4 = 0%Z)) as [->|NEQtval4]; last first.
  { (* Read logically tagged link. Proceed without changing the prev pointer *)
    rewrite bool_decide_false; [|lia]. wp_pures. wp_bind (!ᵃᶜ _)%E.
    rewrite (_: Z.to_nat (Z.of_nat lvl) = lvl); [|lia].

    (* Inv access to perform atomic read again *)
    iInv "SInv" as ">H" "Hclose".
    iDestruct "H" as (γkn5 γr5 γp5 γgn5 lb5 ub5 ML5 kN5) "(%nodes5 & %LP5 & %LPN5 & %NG5 & Hγg' & Hγr5 & Hγkn5 & Hγp5 & Hγgn5 &
      HkN5 & Hnodes5 & HLP5 & HLnode5 & #TNG5 & (%VALdom5 & %VALLP5 & %SubLPN5NG5 & %LPl5 & %LTlb5ub5))".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn5 γr5 γp5 γgn5 lb5 ub5 ML5. clear EQgname. iClear "Hγg'".

    iDestruct (ReachableInv_NodeTracked' with "Hγr5 Tcn2") as %γlcn2nodes5.
    iDestruct (big_sepS_elem_of_acc with "Hnodes5") as "[H Hnodes5]"; [exact γlcn2nodes5|].
    iDestruct "H" as (??????) "(T & #HM & _ & Res & BIGGlvlcn2)".
    iDestruct (NodeTracked'_agree_1 with "Tcn2 T") as %<-. iClear "T".
    iDestruct (meta_agree with "HMcn2 HM") as %EQmeta. inversion EQmeta.
    subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

    iDestruct (big_sepL_lookup_acc with "BIGGlvlcn2") as "[H BIGGlvlcn2]"; [exact HGlvlcn2lvl|]. simpl.
    iDestruct "H" as (El5 omol5 mol5 Vb5) "(Ml5● & omol5↦ & Hγw4● & #Linkl5 & Lastl5)".
    iDestruct (mono_list_lb_own_get with "Hγw4●") as "#Hγw4◯'".
    iDestruct (OmoAuth_Linearizable with "Ml5●") as %OMO_GOODl5.

    iDestruct (view_at_elim with "⊒V4 ⊒Ml4'@V4") as "⊒Ml4'".
    wp_apply (append_only_loc_acquire_read with "[$Ml5● $omol5↦ $⊒Ml4' $⊒V4]"); [solve_ndisj|].
    iIntros (el5 genl5 vl5 Vl5 V5 eVl5 eVln5)
      "(Pures & Ml5● & _ & #UBl5 & #el5✓eVl5 & _ & #el5=eln5 & #⊒V5 & #⊒Ml5@V5 & omol5↦)".
    iDestruct "Pures" as %(Eqgenl5 & eVl5EV & LeV4Vl5V5 & eVln5EV & eVln5SYNC).

    (** Prove that this message should be identical to previous one
        since logically deleted message should be the last one *)
    destruct (decide (keyvcn2 = ub)) as [->|NEQkeyvcn2ub].
    { rewrite (@decide_False _ (ub ≠ ub)); [|lia].
      iDestruct "Linkl4" as (?) "[EINFO [%Hwr %EV]]".
      rewrite Hwr in Eqgenl4. destruct genl4; [|done]. inversion Eqgenl4. subst el4. clear Eqgenl4.
      iDestruct (OmoEinfo_agree with "el4✓eVl4 EINFO") as %<-. iClear "EINFO".
      rewrite EV in eVl4EV. inversion eVl4EV. lia. }
    rewrite !(@decide_True _ (keyvcn2 ≠ ub)); [|lia..].
    iDestruct (mono_list_idx_own_get with "Hγw4◯") as "IDXel4"; [exact Eqgenl4|].
    iDestruct (mono_list_auth_idx_lookup with "Hγw4● IDXel4") as %Eqgenl4'.
    iDestruct (logical_deletion_last_message _ _ _ _ _ _ ub keyvcn2 with "Ml5● [] el4✓eVl4") as %LASTel4.
    { rewrite omo_insert_r_write_op elem_of_list_lookup. by eexists. }
    { rewrite eVl4EV. done. } { done. }
    { rewrite (@decide_True _ (keyvcn2 ≠ ub)); [|lia].
      rewrite omo_insert_r_write_op. iFrame "Linkl5". }
    rewrite omo_insert_r_write_op last_lookup' -omo_write_op_length in LASTel4.

    have EQgenl4 : genl4 = length omol5 - 1.
    { rewrite -!lookup_omo_wr_event in Eqgenl4',LASTel4.
      eapply lookup_omo_inj in Eqgenl4'; [|done|exact LASTel4].
      inversion Eqgenl4'. done. }
    subst genl4. clear LASTel4.

    apply lookup_lt_Some in Eqgenl5 as LTgenl5.
    rewrite -omo_write_op_length in LTgenl5.
    destruct (decide (genl5 = length omol5 - 1)) as [->|NEQgenl5]; last first.
    { iDestruct (OmoLt_get _ _ _ _ _ _ (wr_event genl5) (wr_event (length omol5 - 1)) with "Ml5●") as "#el5<el4".
      { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. }
      { rewrite lookup_omo_wr_event omo_insert_r_write_op. done. } { simpl. lia. }

      iDestruct (big_sepS_elem_of _ _ (length El4) with "UBl5") as "eln4≤el5"; [set_solver-|].
      iDestruct (OmoEq_Le_trans with "el4=eln4 eln4≤el5") as "el4≤el5".
      by iDestruct (OmoLe_Lt_contra with "el4≤el5 el5<el4") as %?. }
    rewrite Eqgenl4' in Eqgenl5. inversion Eqgenl5. subst el5. clear Eqgenl5.
    iDestruct (OmoEinfo_agree with "el4✓eVl4 el5✓eVl5") as %<-. iClear "el5✓eVl5".
    rewrite eVl4EV in eVl5EV. inversion eVl5EV. subst vl5 Vl5. clear eVl5EV.

    (* Close the invariant *)
    iDestruct ("BIGGlvlcn2" with "[Ml5● omol5↦ Hγw4● Lastl5]") as "BIGGlvlcn2".
    { repeat iExists _. iFrame "Ml5● omol5↦". rewrite omo_insert_r_write_op.
      iFrame "Hγw4● Lastl5". rewrite (@decide_True _ (keyvcn2 ≠ ub)); [|lia]. iFrame "Linkl5". }
    iDestruct ("Hnodes5" with "[Res BIGGlvlcn2]") as "Hnodes5".
    { repeat iExists _. iFrame "Tcn2 HMcn2 Res BIGGlvlcn2". done. }
    iMod ("Hclose" with "[Hγr5 Hγkn5 Hγp5 Hγgn5 HkN5 HLP5 HLnode5 Hnodes5]") as "_".
    { repeat iExists _. iFrame "∗#%". done. }

    iModIntro. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.

    (* Get the information of the message that we've just read *)
    iDestruct (big_sepL_lookup with "Linkl5") as "H"; [exact Eqgenl4'|].
    iDestruct "H" as (? node4 ?? keyvn4 Vkn4 Glvln4) "(el4✓eVl4' & [%eVl4EV' _] & _ & HMn4 & Tn4 &
      (%LTlvlGlvln4 & %LeVkn4Vl4 & %LEkeyvcn2keyvn4) & Hlvl)".
    iDestruct (OmoEinfo_agree with "el4✓eVl4 el4✓eVl4'") as %<-. iClear "el4✓eVl4'".
    rewrite eVl4EV in eVl4EV'. inversion eVl4EV'. subst oloc4 tval Vm. clear eVl4EV'.
    destruct Htval4 as [-> | [-> _]]; [done|].

    (* Prepare loop invariant *)
    iAssert (FindLoopInv2' γr γgn γh γkeyv pvl1 keyv ML lc lvl V2 M)%I
      with "[lc↦ lc₁↦ lc₂↦]" as "LInv'".
    { repeat iExists _. iFrame. iFrame "⊒V4". iSplitL; [|solve_lat].
      repeat iExists _. iFrame "HMn4 Tn4".
      iSplit. { repeat iExists _. iFrame "HMpn2". }
      iSplit. { repeat iExists _. iFrame "Tpn2". }
      iSplit.
      { iPureIntro. split_and!; try done; [lia|solve_lat|solve_lat|].
        rewrite lookup_lt_is_Some. done. }
      destruct (decide (lvl = 0)) as [->|NEQlvl0].
      - iDestruct "LInv" as (p pidx) "LInv".
        iDestruct "LInv" as (??????????) "((%Hlih & %EQLenPLz & %Hlip & %Hlif & %Hzp & %Hzf & %LTzpkeyv & %LTzfkeyvcn2 & %eVlfEV) &
          Tpn2' & lif✓eVlf & OPph & PATH✓ & lif↦ₗcn2 & Thn & Alive & CASEML & BIG1 & BIG2 & BIG3 & %INCR & BIG4 & CON & BIG5)".
        iDestruct (NodeTracked'_agree_2 with "Tpn2 Tpn2'") as %->. iClear "Tpn2'".
        iDestruct "lif↦ₗcn2" as (?) "[Tcn2' lif↦ₗcn2]".
        iDestruct (NodeTracked'_agree_2 with "Tcn2 Tcn2'") as %<-. iClear "Tcn2'".
        rewrite !list_lookup_fmap HGlvlcn2lvl in Hγlcn2. inversion Hγlcn2. subst γlcn2. clear Hγlcn2.
        have NZp : length p ≠ 0 by destruct p.
        iDestruct "Hlvl" as "(%LTkeyvcn2keyvn4 & _ & _ & el4↦ₗnode4 & _)".

        set lin := Link γl4 el4.
        iExists (p ++ [lin]),pidx. iExists (Lz ++ [keyvcn2]),lih,lip,lin,zp,keyvcn2. iExists eVl4,hn,1%Z,ph.
        iFrame "Tpn2 el4✓eVl4 OPph el4↦ₗnode4 Thn Alive CASEML".
        iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL.
        + iPureIntro. rewrite !app_length !last_snoc eVl4EV /=. split_and!; try done.
          * rewrite lookup_app_l; [done|lia].
          * lia.
          * rewrite lookup_app_l; [done|]. apply lookup_lt_Some in Hlip as LT. lia.
          * rewrite lookup_app_l; [done|]. apply lookup_lt_Some in Hzp as LT. lia.
        + rewrite (_: ph ++ p ++ [lin] = (ph ++ p) ++ [lin]); [|by simplify_list_eq].
          iApply (PathConsistency_snoc with "PATH✓ []").
          * rewrite last_app Hlif. done.
          * iFrame "lif↦ₗcn2".
        + iApply big_sepL_snoc. iFrame "BIG1".
          repeat iExists _. iFrame "Tcn2 IDXel4".
          repeat iExists _. iFrame "HMcn2".
          iPureIntro. rewrite !list_lookup_fmap !HGlvlcn2lvl. done.
        + iApply big_sepL_snoc. iSplitL.
          * iApply (big_sepL_impl with "BIG2"). iModIntro.
            iIntros (???) "H". iDestruct "H" as (???) "[H [%EV %LE]]".
            repeat iExists _. iFrame "H". iPureIntro. split; [done|]. solve_lat.
          * repeat iExists _. iFrame "el4✓eVl4".
            iPureIntro. rewrite eVl4EV. split; [done|]. solve_lat.
        + iApply big_sepL_snoc. iFrame "BIG3". iExists _. iFrame "M⊢Ml4 UBl4".
        + iPureIntro. intros i i' z z' Hi Hi' LTii'.
          apply lookup_lt_Some in Hi' as LTi'. rewrite app_length /= in LTi'.
          destruct (decide (i' = length Lz)) as [->|NEQi'].
          * rewrite lookup_app_1_eq in Hi'. inversion Hi'. subst z'. clear Hi'.
            rewrite lookup_app_l in Hi; [|lia].
            destruct (decide (i = length Lz - 1)) as [->|NEQi].
            -- rewrite -last_lookup' Hzf in Hi. inversion Hi. subst z. clear Hi. lia.
            -- rewrite last_lookup' in Hzf.
               have LT : (z < zf)%Z. { eapply INCR; try done. lia. }
               lia.
          * rewrite !lookup_app_l in Hi,Hi'; [|lia..].
            by eapply INCR.
        + iApply big_sepL2_snoc. iFrame "BIG4".
          iExists _. iFrame "Tcn2". repeat iExists _. iFrame "HMcn2".
        + iIntros (i li li' Hli Hli'). apply lookup_lt_Some in Hli' as LTSi. rewrite app_length /= in LTSi.
          destruct (decide (i = length p - 1)) as [->|NEQi].
          * rewrite Nat.sub_add in Hli'; [|lia]. rewrite lookup_app_1_eq in Hli'. inversion Hli'. subst li'. clear Hli'.
            rewrite lookup_app_l in Hli; [|lia]. rewrite -last_lookup' Hlif in Hli. inversion Hli. subst li. clear Hli.
            repeat iExists _. iFrame "lif✓eVlf Tcn2". iPureIntro. rewrite eVlfEV. done.
          * rewrite !lookup_app_l in Hli,Hli'; [|lia..]. by iApply "CON".
        + apply lookup_lt_Some in Hlip as LTpidx. rewrite drop_app_le; [|lia].
          iApply big_sepL_snoc. iFrame "BIG5".
          repeat iExists _. iFrame "el4✓eVl4". iPureIntro. rewrite eVl4EV. done.
      - iFrame "LInv". }

    iApply ("IH2" with "AU †lc pn1₁↦ LInv'"). }

  (* We've just read a link with tag = 0 *)
  clear Htval4. simpl. wp_pures. rewrite shift_0. wp_read. wp_pures.
  have [LTkeyvcn2keyv|LEkeyvkeyvcn2] : (keyvcn2 < keyv ∨ keyv ≤ keyvcn2)%Z by lia.
  { (* Continue traversing *)
    rewrite bool_decide_true; [|lia]. wp_pures. rewrite shift_0. wp_write.
    wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.

    (* Get information of the link we've previously read *)
    rewrite (@decide_True _ (keyvcn2 ≠ ub)); [|lia].
    iDestruct (big_sepL_lookup with "Linkl4") as "H"; [exact Eqgenl4|].
    iDestruct "H" as (? node4 ?? keyvn4 Vkn4 Glvln4) "(el4✓eVl4' & [%eVl4EV' _] & _ & HMn4 & Tn4 &
      (%LTlvlGlvln4 & %LeVkn4Vl4 & %LEkeyvcn2keyvn4) & Hlvl)".
    iDestruct (OmoEinfo_agree with "el4✓eVl4 el4✓eVl4'") as %<-. iClear "el4✓eVl4'".
    rewrite eVl4EV in eVl4EV'. inversion eVl4EV'. subst oloc4 tval Vm. clear eVl4EV'.

    (* Prepare loop invariant *)
    iAssert (FindLoopInv2' γr γgn γh γkeyv pvl1 keyv ML lc lvl V2 M)%I
      with "[lc↦ lc₁↦ lc₂↦]" as "LInv'".
    { repeat iExists _. iFrame. iFrame "⊒V4". iSplit; [|solve_lat].
      repeat iExists _. iFrame "HMn4 Tn4".
      iSplit. { repeat iExists _. iFrame "HMcn2". }
      iSplit. { repeat iExists _. iFrame "Tcn2". }
      iSplit.
      { iPureIntro. split_and!; try done; [solve_lat|solve_lat|].
        rewrite lookup_lt_is_Some. done. }
      destruct (decide (lvl = 0)) as [->|NEQlvl0].
      - iDestruct "LInv" as (p pidx) "LInv".
        iDestruct "LInv" as (??????????) "((%Hlih & %EQLenPLz & %Hlip & %Hlif & %Hzp & %Hzf & %LTzpkeyv & %LTzfkeyvcn2 & %eVlfEV) &
          Tpn2' & lif✓eVlf & OPph & PATH✓ & lif↦ₗcn2 & Thn & Alive & CASEML & BIG1 & BIG2 & BIG3 & %INCR & BIG4 & CON & BIG5)".
        iDestruct (NodeTracked'_agree_2 with "Tpn2 Tpn2'") as %->. iClear "Tpn2'".
        iDestruct "lif↦ₗcn2" as (?) "[Tcn2' lif↦ₗcn2]".
        iDestruct (NodeTracked'_agree_2 with "Tcn2 Tcn2'") as %<-. iClear "Tcn2'".
        rewrite !list_lookup_fmap HGlvlcn2lvl in Hγlcn2. inversion Hγlcn2. subst γlcn2. clear Hγlcn2.
        have NZp : length p ≠ 0 by destruct p.

        iDestruct "Hlvl" as "(%LTkeyvcn2keyvn4 & _ & _ & lin↦ₗnode4 & _)".

        set lin := Link γl4 el4.
        iExists (p ++ [lin]),(length p). iExists (Lz ++ [keyvcn2]),lih,lin,lin,keyvcn2,keyvcn2,eVl4. iExists hn,0%Z,ph.
        iFrame "Tcn2 el4✓eVl4 OPph Thn Alive CASEML lin↦ₗnode4".
        iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL.
        + iPureIntro. rewrite !app_length !last_snoc eVl4EV /=. split_and!; try done.
          * rewrite lookup_app_l; [done|lia].
          * lia.
          * rewrite lookup_app_1_eq. done.
          * rewrite EQLenPLz lookup_app_1_eq. done.
        + rewrite (_: ph ++ p ++ [lin] = (ph ++ p) ++ [lin]); [|by simplify_list_eq].
          iApply (PathConsistency_snoc with "PATH✓ []").
          * rewrite last_app Hlif. done.
          * iFrame "lif↦ₗcn2".
        + iApply big_sepL_snoc. iFrame "BIG1".
          repeat iExists _. iFrame "Tcn2". iSplit.
          * repeat iExists _. iFrame "HMcn2". iPureIntro. rewrite !list_lookup_fmap HGlvlcn2lvl. done.
          * iDestruct (mono_list_idx_own_get with "Hγw4◯") as "IDX"; [exact Eqgenl4|]. iFrame "IDX".
        + iApply big_sepL_snoc. iSplitL.
          * iApply (big_sepL_impl with "BIG2"). iModIntro. iIntros (???) "H".
            iDestruct "H" as (???) "[H [%EV %LE]]".
            repeat iExists _. iFrame "H". iPureIntro. split; [done|]. solve_lat.
          * repeat iExists _. iFrame "el4✓eVl4". iPureIntro. rewrite eVl4EV. split; [done|]. solve_lat.
        + iApply big_sepL_snoc. iFrame "BIG3". repeat iExists _. iFrame "M⊢Ml4 UBl4".
        + iPureIntro. intros. apply lookup_lt_Some in H0 as LTi'. rewrite app_length /= in LTi'.
          destruct (le_lt_dec (length Lz) i') as [LEi'|LTi'a].
          * have EQi' : i' = length Lz by lia. subst i'.
            rewrite lookup_app_1_eq in H0. inversion H0. subst z'. clear H0.
            rewrite lookup_app_l in H; [|lia].

            destruct (le_lt_dec (length Lz - 1) i) as [LE|LT].
            -- have EQi : i = length p - 1 by lia. subst i.
               rewrite EQLenPLz -last_lookup' Hzf in H. inversion H. subst z. clear H. lia.
            -- have ? : (z < zf)%Z. { eapply INCR; try done. rewrite -last_lookup'. done. } lia.
          * rewrite lookup_app_l in H; [|lia]. rewrite lookup_app_l in H0; [|lia].
            eapply INCR; try done.
        + iApply big_sepL2_snoc. iFrame "BIG4". repeat iExists _. iFrame "Tcn2".
          repeat iExists _. iFrame "HMcn2".
        + iIntros (i li li' Hi HSi). apply lookup_lt_Some in HSi as LTSi. rewrite app_length /= in LTSi.
          destruct (le_lt_dec (length p) (i + 1)) as [LE|LT].
          * have EQi : i = length p - 1 by lia. subst i.
            rewrite Nat.sub_add in HSi; [|lia]. rewrite lookup_app_1_eq in HSi. inversion HSi. subst li'. clear HSi.
            rewrite lookup_app_l in Hi; [|lia]. rewrite -last_lookup' Hlif in Hi. inversion Hi. subst li. clear Hi.
            repeat iExists _. iFrame "lif✓eVlf Tcn2". rewrite eVlfEV. done.
          * rewrite lookup_app_l in Hi; [|lia]. rewrite lookup_app_l in HSi; [|lia].
            iApply ("CON" $! i li li' with "[] []"); done.
        + iClear "#". rewrite drop_ge; [simpl;done|]. rewrite !app_length /=. lia.
      - iExists lvl. repeat iExists _. iFrame "M⊢Ml4 UBl4 el4✓eVl4".
        iSplit; last iSplit. 2: { repeat iExists _. iFrame "HMcn2". }
        + iPureIntro. rewrite !list_lookup_fmap HGlvlcn2lvl.
          split_and!; try done; [by right|].
          rewrite eVl4EV. by eexists.
        + iDestruct (mono_list_idx_own_get with "Hγw4◯") as "IDX"; [exact Eqgenl4|].
          iExists _. iFrame "IDX". }

    iApply ("IH2" with "AU †lc pn1₁↦ LInv'"). }

  (* Finish traversing on this level *)
  iClear "IH2". rewrite bool_decide_false; [|lia]. wp_seq. wp_op.
  destruct LtLENGlvlpn2lvl as [[[γl5 γsl5] γw5] HGlvlpn2lvl].

  destruct (decide (lvl = 0)) as [->|NEQlvl0]; last first.
  { (* Go to the next level *)
    (* Prepare loop invariant *)
    set pvl4 := take lvl pvl1 ++ #pn2 :: drop (S lvl) pvl1.
    set svl4 := take lvl svl1 ++ #cn2 :: drop (S lvl) svl1.

    iAssert (FindLoopInv1' γr γgn keyv γkeyv l lc M (lvl - 1) ML V0')%I
      with "[lc↦ lc₁↦ lc₂↦]" as "LInv'".
    { iExists pvl4,svl4. repeat iExists _. iFrame. iFrame "⊒V4".
      iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL.
      - iExists _. iFrame.
      - iPureIntro. clear -LeV0'V1 LeV1Vl2V2 LeV2V2' LeV2'Vl4V4; solve_lat.
      - iPureIntro. rewrite !app_length /= !take_length !drop_length. lia.
      - rewrite reverse_app reverse_cons.
        rewrite (_: ML - (lvl - 1) = length (reverse (drop (S lvl) pvl1) ++ [ #pn2])); last first.
        { rewrite app_length reverse_length drop_length /=. lia. }
        rewrite take_app_length. iApply big_sepL_snoc. iSplitL.
        + rewrite -{1}(take_drop (S lvl) pvl1) reverse_app (_: ML - lvl = length (reverse (drop (S lvl) pvl1))); last first.
          { rewrite reverse_length drop_length. lia. }
          rewrite take_app_length. iApply (big_sepL_impl with "BIGpvl1"). iClear "#".
          iModIntro. iIntros (???) "H". iDestruct "H" as (?????) "(%Pures & HM & T & ⊒Ml)".
          have LeV1V4 : V1 ⊑ V4 by clear -LeV1Vl2V2 LeV2V2' LeV2'Vl4V4; solve_lat.
          iDestruct (view_at_mono_2 _ V4 with "⊒Ml") as "⊒Ml'"; [solve_lat|].
          clear Htval2. des. repeat iExists _. iFrame "HM T ⊒Ml'".
          iPureIntro. split_and!; try done. solve_lat.
        + repeat iExists _. iSplitL; last iSplitL; last iSplitL.
          2: { repeat iExists _. iFrame "HMpn2". }
          2: { iExists _. iFrame "Tpn2". }
          * iPureIntro. split_and!; try done; [|solve_lat].
            rewrite reverse_length drop_length (_: ML - (length pvl1 - S lvl) = lvl); [|lia].
            rewrite !list_lookup_fmap HGlvlpn2lvl. done.
          * iApply (view_at_mono with "⊒Mpn2@Vkpn2"); [solve_lat|]. iIntros "⊒pn2".
            iDestruct (big_sepL_lookup with "⊒pn2") as "H"; [exact HGlvlpn2lvl|]. done.
      - (* FIXME: duplication with before *)
        rewrite reverse_app reverse_cons.
        rewrite (_: ML - (lvl - 1) = length (reverse (drop (S lvl) svl1) ++ [ #cn2])); last first.
        { rewrite app_length reverse_length drop_length /=. lia. }
        rewrite take_app_length. iApply big_sepL_snoc. iSplitL.
        + rewrite -{1}(take_drop (S lvl) svl1) reverse_app (_: ML - lvl = length (reverse (drop (S lvl) svl1))); last first.
          { rewrite reverse_length drop_length. lia. }
          rewrite take_app_length. iApply (big_sepL_impl with "BIGsvl1"). iClear "#".
          iModIntro. iIntros (???) "H". iDestruct "H" as (?????) "(%Pures & HM & T & ⊒Ml)".
          have LeV1V4 : V1 ⊑ V4 by clear -LeV1Vl2V2 LeV2V2' LeV2'Vl4V4; solve_lat.
          iDestruct (view_at_mono_2 _ V4 with "⊒Ml") as "⊒Ml'"; [solve_lat|].
          clear Htval2. des. repeat iExists _. iFrame "HM T ⊒Ml'".
          iPureIntro. split_and!; try done. solve_lat.
        + repeat iExists _. iSplitL; last iSplitL; last iSplitL.
          2: { repeat iExists _. iFrame "HMcn2". }
          2: { iExists _. iFrame "Tcn2". }
          * iPureIntro. split_and!; try done; [|solve_lat].
            rewrite reverse_length drop_length (_: ML - (length svl1 - S lvl) = lvl); [|lia].
            rewrite !list_lookup_fmap HGlvlcn2lvl. done.
          * iApply (view_at_mono with "⊒Mcn2@Vkcn2"); [solve_lat|]. iIntros "⊒cn2".
            iDestruct (big_sepL_lookup with "⊒cn2") as "H"; [exact HGlvlcn2lvl|]. done.
      - rewrite /FindLoopInv1InnerCase (@decide_False _ (lvl - 1 = ML)); [|lia].
        rewrite Nat.sub_add; [|lia]. iSplitL.
        + iDestruct "LInv" as (???????) "[[%CASElvl' %Pures] Res]".
          repeat iExists _. iFrame "Res". iPureIntro. split; [|done].
          clear Htval2. des; [|by right]. left. split; [|done].
          rewrite lookup_app_r; [|by rewrite take_length; lia].
          rewrite take_length Nat.min_l; [|lia]. rewrite (_: lvl' - lvl = S (lvl' - lvl - 1)); [|lia].
          simpl. rewrite lookup_drop (_: S lvl + (lvl' - lvl - 1) = lvl'); [|lia]. done.
        + iPureIntro. rewrite lookup_app_r; [|by rewrite take_length; lia].
          rewrite (_: lvl - length (take lvl pvl1) = 0); [|by rewrite take_length; lia]. done. }

    rewrite (_: (Z.of_nat lvl - 1 = Z.of_nat (lvl - 1))%Z); [|lia].
    iApply ("IH1" $! (lvl - 1) with "[] AU †lc LInv'"). iPureIntro. lia. }

  (* Finished traversal on the bottom level *)
  iClear "IH1".
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read.
  wp_pures. rewrite shift_0. wp_read. wp_op. wp_let.

  (* Physical cleanup of cursor *)
  iDestruct "lc₂↦" as (vc) "lc₂↦".
  rewrite -(own_loc_na_vec_singleton (lc >> 2)).
  rewrite (_: lc >> 2 = lc >> 1 >> 1); [|by rewrite shift_lblock_assoc].
  iCombine "lc₁↦ lc₂↦" as "lc₁↦". rewrite -own_loc_na_vec_cons.
  iCombine "lc↦ lc₁↦" as "lc↦". rewrite -own_loc_na_vec_cons.
  wp_apply (wp_delete with "[$lc↦ †lc]"); [solve_ndisj|simpl;lia|..].
  { iLeft. simpl. rewrite (_: Z.to_nat 3 = 3); [|lia]. done. }

  iIntros "_". wp_apply wp_fupd. wp_pures.
  rewrite !list_lookup_fmap HGlvlcn2lvl in Hγlcn2. inversion Hγlcn2. subst γlcn2. clear Hγlcn2.
  rewrite !list_lookup_fmap HGlvlpn2lvl in Hγlpn2. inversion Hγlpn2. subst γlpn2. clear Hγlpn2.

  iDestruct "LInv" as (p pidx) "LInv".
  iMod (get_traversal_postcondition _ Vl4 V4 Vkcn2 Vkpn2 with "LInv HMpn2 Tpn2 HMcn2 Tcn2 ⊒M el4✓eVl4 M⊢Ml4 UBl4 [] Hγg
    SInv keyv↪γ Iγh Tγh []") as "H".
  5-6: lia. 1-4,8: done. 1-3: solve_lat.
  { iDestruct (mono_list_idx_own_get with "Hγw4◯") as "IDX"; [exact Eqgenl4|].
    iExists _. iFrame "IDX". } { iExists _. iFrame "HMl". }

  iDestruct "H" as (??????????) "(%gen & #ST◯ & #GNγkeyv & #GL◯ & #links◯ & #OPli & #InESet & #⊒liop@V4 &
    (%STgen & %UBgen & %LeVkV4 & %GLgen & %linksidx & %EQgen))".

  (* Now we insert a new event and commit *)
  (* Inv access *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn5 γr5 γp5 γgn5 lb5 ub5 ML5 kN5) "(%nodes5 & %LP5 & %LPN5 & %NG5 & Hγg' & Hγr5 & Hγkn5 & Hγp5 & Hγgn5 &
    HkN5 & Hnodes5 & HLP5 & HLnode5 & #TNG5 & (%VALdom5 & %VALLP5 & %SubLPN5NG5 & %LPl5 & %LTlb5ub5))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn5 γr5 γp5 γgn5 lb5 ub5 ML5. clear EQgname. iClear "Hγg'".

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
  set eVop := mkOmoEvent (Lookup (bool_decide (keyvcn2 = keyv))) V4 M'.

  iDestruct (OmoAuth_OmoSnapStates with "Mkeyv● ST◯") as %[LEomok5 LEstlistk5].
  iAssert (@{V4} OmoEview γkeyv M)%I with "[]" as "⊒M@V4".
  { have ? : V0' ⊑ V4 by clear -LeV0'V1 LeV1Vl2V2 LeV2V2' LeV2'Vl4V4; solve_lat.
    iFrame "⊒M@V0'". }

  (* Insert a new event *)
  iMod (OmoAuth_insert_ro_gen_no_Token with "Mkeyv● ⊒M@V4 []") as "(Mkeyv● & #⊒M'@V4 & _ & #opId✓eVop & RCOMMIT)".
  { have ? : step opId eVop (bool_decide (keyvcn2 = keyv), Vk) (bool_decide (keyvcn2 = keyv), Vk).
    { destruct (bool_decide (keyvcn2 = keyv)); eapply per_key_step_Lookup; try done; set_solver-. }
    iPureIntro. split_and!; try done.
    - eapply prefix_lookup_Some; try done.
    - rewrite /OmoUBgen. intros. apply UBgen in H as [eidx [Heidx LT]].
      exists eidx. split; [|done]. eapply lookup_omo_mono; try done. }

  set Ek5' := Ek5 ++ [eVop].
  set omok5' := omo_insert_r omok5 gen opId.

  iAssert (|==> OmoHbToken γkeyv γskeyv Ek5' omok5' GL5.*2 opId _ ∗
    [∗ list] li' ∈ (li :: op),
      OmoHbSingletonS γr γgn γkeyv li'.(node) opId li'.(eid) ∗
      EdgeSetInv γr γgn li' (EdgeSetInvHb γkn γr γgn γkeyv li' opId))%I
          with "[Mkeyv●]" as ">[Mkeyv● #opId⊒liop]".
  { simpl. iDestruct "⊒liop@V4" as "[[⊒li@V4 EInv⊒li@V4] ⊒op@V4]".
    iMod (OmoHbSingletonS_new with "Mkeyv● opId✓eVop ⊒li@V4") as "[Mkeyv● #opId⊒li]"; [done|].
    iMod (EdgeSetInvHb_new with "Mkeyv● opId✓eVop EInv⊒li@V4") as "[Mkeyv● #EInvopId⊒li]"; [done|].
    iMod (OldestPathHb_new with "Mkeyv● opId✓eVop ⊒op@V4") as "[Mkeyv● opId⊒op]"; [done|].
    iModIntro. iFrame "opId⊒li EInvopId⊒li Mkeyv● opId⊒op". }

  iDestruct (OmoHbToken_finish with "Mkeyv●") as "[Mkeyv● Mkeyv●']".

  have LTgen : gen < length omok5.
  { apply lookup_lt_Some in STgen.
    apply prefix_length in LEstlistk5 as H.
    rewrite EQlenSTk5. clear -STgen H.
    (* FIXME: naive `lia` does not work *)
    have H' : ∀ (a b c : nat), a < b → b ≤ c → a < c by lia.
    by eapply H'. }

  (* Do an actual commit *)
  iMod ("Commit" $! (bool_decide (keyvcn2 = keyv)) with "[$⊒V4 Mkeyv●' RCOMMIT]") as "HΦ".
  { iSplitL "Mkeyv●'"; [repeat iExists _; iFrame "∗#"|]. iSplitL.
    - have LeV0'V4 : V0' ⊑ V4 by clear -LeV0'V1 LeV1Vl2V2 LeV2V2' LeV2'Vl4V4; solve_lat.
      repeat iExists _. iFrame "Hγg SInv Tγh Iγh HMl keyv↪γ".
      iDestruct (view_at_elim with "⊒V4 ⊒M'@V4") as "$".
      iDestruct (view_at_elim with "⊒V0' ⊒Mh0@V0'") as "$".
      iDestruct (view_at_elim with "⊒V0' ⊒Vkl@V0'") as "$". done.
    - iPureIntro. clear -LeV0V0' LeV0'V1 LeV1Vl2V2 LeV2V2' LeV2'Vl4V4; solve_lat. }

  (* Close the invariant *)
  iMod ("Hclose" with "[-HΦ]") as "_".
  { iNext. repeat iExists _.
    iFrame "Hγg Hγr5 Hγkn5 Hγp5 Hγgn5 Hnodes5 HLP5 HLnode5 TNG5". iSplitL.
    - iApply "HkN5". repeat iExists _. iFrame "GL5● HGL5 GNγkeyv keyv↪γ Mkeyv●".
      iSplit. { iPureIntro. split; [done|]. rewrite omo_insert_r_length. done. }

      iApply (HbLinks_insert_r with "HBlinks5"); [done|].
      repeat iExists _. iFrame "GL◯ links◯ InESet OPli opId⊒liop". done.
    - iPureIntro. split_and!; try done. }

  iModIntro. by iApply "HΦ".
Qed.

End Skiplist_contains.
