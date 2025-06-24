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

Section proof_queue_find.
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

Lemma queue_find_spec : queue_find_spec'.
Proof.
  intros N DISJ l PL SL pvl svl tid γg γkn γr γp γgn γkeyv γskeyv M V0 keyv lb ub.
  intros ML LT1 LT2. iIntros "#⊒V0 #SeenKey #keyv↪γ #Hγg".
  iIntros (Φ) "!> (PL↦ & SL↦ & %LENpvl & %LENsvl) HΦ".

  wp_lam. wp_apply wp_new; [done|lia|done|].
  iIntros (lc) "([†lc|%] & lc↦ & _)"; [|lia].
  rewrite !own_loc_na_vec_cons shift_lblock_assoc /=.
  iDestruct "lc↦" as "(lc↦ & lc₁↦ & lc₂↦ & _)". wp_let.

  (* Prepare loop invariant for `queue_find_inner` *)
  iAssert (FindLoopInvBase PL SL lc ML)%I with "[PL↦ SL↦ lc↦ lc₁↦ lc₂↦]" as "LInv".
  { repeat iExists _. iFrame. iSplitL "lc↦"; [iExists _; iFrame|].
    iSplitL "lc₁↦"; [iExists _; iFrame|]. iSplitL "lc₂↦"; [iExists _; iFrame|]. done. }
  iLöb as "IH1".

  clear svl pvl LENpvl LENsvl.
  iDestruct "LInv" as (pvl svl) "(PL↦ & SL↦ & [%vc lc↦] & [%vc1 lc₁↦] & [%vc2 lc₂↦] &
    [%LENpvl %LENsvl])".
  wp_pures. rewrite shift_0. wp_write. clear vc.

  (* Prepare loop invariant for `queue_find_inner_level` *)
  iDestruct (view_at_intro_incl with "SeenKey ⊒V0") as (V0') "(⊒V0' & %LeV0V0' & SeenKey@V0')".
  iPoseProof "SeenKey@V0'" as (??????? γk γks γh Vkl)
    "(Hγg@V0' & keyv↪γ@V0' & ⊒M@V0' & SInv@V0' & Tγh@V0' & Iγh@V0' & HMl@V0' & ⊒Mh0@V0' & ⊒Vkl@V0' & %CONDkeyv)".
  iDestruct (view_at_elim with "⊒V0' Hγg@V0'") as "Hγg'". iClear "Hγg@V0'".
  iDestruct (view_at_elim with "⊒V0' SInv@V0'") as "SInv". iClear "SInv@V0'".
  iDestruct (view_at_elim with "⊒V0' Tγh@V0'") as "Tγh". iClear "Tγh@V0'".
  iDestruct (view_at_elim with "⊒V0' Iγh@V0'") as "Iγh". iClear "Iγh@V0'".
  iDestruct (view_at_elim with "⊒V0' HMl@V0'") as "HMl". iClear "HMl@V0'".
  iDestruct (view_at_elim with "⊒V0' keyv↪γ@V0'") as "keyv↪γ'". iClear "keyv↪γ@V0'".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn0 γr0 γp0 γgn0 lb0 ub0 ML0. clear EQgname. iClear "Hγg'".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".

  iAssert (∃ lvl, FindLoopInv1 γr γgn keyv γkeyv l PL SL lc M lvl ML V0' ∧ ⌜ lvl = ML ⌝)%I
    with "[lc↦ lc₁↦ lc₂↦ PL↦ SL↦]" as (lvl) "[LInv %EQlvl]".
  { iExists ML. iSplit; [|done]. repeat iExists _. iFrame "PL↦ SL↦ ⊒V0' lc↦".
    iSplitL "lc₁↦"; [iExists _;iFrame|].
    iSplitL "lc₂↦"; [iExists _;iFrame|].
    iSplit; [done|]. iSplit; [done|].
    rewrite (_: ML - ML = 0); [|lia]. rewrite !take_0 /=.
    rewrite /FindLoopInv1InnerCase decide_True; [|lia]. iPureIntro. done. }
  rewrite {2}(_: LitInt (Z.of_nat ML) = LitInt (Z.of_nat lvl)); [|by subst lvl].
  have LElvl : lvl ≤ ML by lia. clear EQlvl vc1 vc2.

  iLöb as "IH2" forall (lvl LElvl).
  iDestruct "LInv" as (pvl1 svl1 pn1 V1)
    "(PL↦ & SL↦ & lc↦ & lc₁↦ & lc₂↦ & #⊒V1 & %LeV0'V1 & LInvInner)".
  iDestruct "LInvInner" as "([%LENpvl1 %LENsvl1] & #BIGpvl1 & #BIGsvl1 & #CASElvl)".

  wp_pures. rewrite bool_decide_false; [|lia].
  wp_pures. rewrite shift_0. wp_read. wp_pures.
  rewrite -[Z.to_nat 1]/(1%nat). wp_bind (! _)%E.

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
    "(T & #HMpn1 & (%Hγlpn1 & %LeLENGlvlpn1 & %EQLENGlvlpn1 & %CONDkeyvpn1lb) & Res & NMI & BIGGlvlpn1)".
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
  iDestruct (view_at_elim with "⊒V1 Res'") as "(_ & _ & _ & (%q1 & _ & pn1₁↦ & _))".
  wp_read.

  (* Close the invariant *)
  iDestruct ("Hnodes1" with "[Res NMI BIGGlvlpn1]") as "Hnodes1".
  { repeat iExists _. iFrame "Tpn1 HMpn1 NMI BIGGlvlpn1 Res". done. }
  iMod ("Hclose" with "[Hγr1 Hγkn1 Hγp1 Hγgn1 HkN1 HLP1 HLnode1 Hnodes1]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  iModIntro. wp_pures. rewrite -[Z.to_nat 1]/(1%nat).
  rewrite (_: Z.to_nat (Z.of_nat lvl) = lvl); [|lia]. wp_bind (!ᵃᶜ _)%E.

  (* Inv access for atomic read *)
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn2 γr2 γp2 γgn2 lb2 ub2 ML2 kN2) "(%nodes2 & %LP2 & %LPN2 & %NG2 & Hγg' & Hγr2 & Hγkn2 & Hγp2 & Hγgn2 &
    HkN2 & Hnodes2 & HLP2 & HLnode2 & #TNG2 & (%VALdom2 & %VALLP2 & %SubLPN2NG2 & %LPl2 & %LTlb2ub2))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn2 γr2 γp2 γgn2 lb2 ub2 ML2. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tpn1") as %γpn1nodes2.
  iDestruct (big_sepS_elem_of_acc with "Hnodes2") as "[H Hnodes2]"; [exact γpn1nodes2|].
  iDestruct "H" as (??????) "(T & HM & _ & Res & NMI & BIGGlvlpn1)".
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
      iDestruct (view_at_elim with "⊒V1 Res") as "(_ & _ & BIG & _)".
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
      iDestruct (view_at_elim with "⊒V1 Res") as "(_ & _ & BIG & _)".
      iDestruct (big_sepL_lookup with "BIG") as "H"; [exact HGlvlpn1lvl|]. done. }

  iAssert (OmoEview γkeyv M)%I with "[]" as "#⊒M".
  { iDestruct (view_at_elim with "⊒V0' ⊒M@V0'") as "⊒M". iFrame "⊒M". }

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
      subst genkpn1 keyvpn1 Vkpn1 Glvlpn1 nxtpn1. clear EQmeta. done.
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
    "(el2✓eVl2' & [%eVl2EV' %Htval2] & _ & _ & HMnode2 & [%γln2 Tnode2] &
      (%LTlvlGlvlnode2 & %LeVknode2Vl2 & %Ltkeyvpn1keyvnode2) & Hlvl')".
  iDestruct (OmoEinfo_agree with "el2✓eVl2 el2✓eVl2'") as %<-. iClear "el2✓eVl2'".
  rewrite eVl2EV in eVl2EV'. inversion eVl2EV'. subst vl2 Vm. clear eVl2EV'.

  iDestruct ("BIGGlvlpn1" with "[Ml2● omol2↦ Hγw2● Hlvl]") as "BIGGlvlpn1".
  { repeat iExists _. iFrame "Ml2● omol2↦". rewrite omo_insert_r_write_op.
    iFrame "Hγw2● Hlvl". rewrite (@decide_True _ (keyvpn1 ≠ ub)); [|lia]. iFrame "Linkl2". }
  iDestruct ("Hnodes2" with "[Res NMI BIGGlvlpn1]") as "Hnodes2".
  { repeat iExists _. iFrame "Tpn1 HMpn1 Res NMI BIGGlvlpn1". done. }

  (* Before closing the invariant, prepare loop invariant for `queue_find_inner_level_inner` *)
  iAssert (FindLoopInv2Inner γr γgn γh γkeyv pvl1 keyv ML lvl V2 pn1 node2 M)%I with "[]" as "#LInv".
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

      iExists [(Link γl2 el2)]. rewrite /= /FindLoopInv2Bottom.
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

  iModIntro. wp_pures.
  iDestruct "lc₁↦" as (v) "lc₁↦". wp_write. clear v.

  (* Prepare a loop invariant *)
  iAssert (FindLoopInv2 γr γgn γh γkeyv pvl1 keyv ML lc lvl V2 M)%I
    with "[lc↦ lc₁↦ lc₂↦]" as "LInv'".
  { repeat iExists _. iFrame. iFrame "⊒V2 LInv". done. }
  iClear "LInv". iRename "LInv'" into "LInv". iLöb as "IH3".

  iDestruct "LInv" as (pn2 cn2 V2') "(lc↦ & lc₁↦ & lc₂↦ & #⊒V2' & LInv & %LeV2V2')".
  iDestruct "LInv" as "#LInv".
  iDestruct "LInv" as (keyvpn2 keyvcn2 Vkpn2 Vkcn2 Glvlpn2 Glvlcn2) "((%genkpn2 & %nxtpn2 & HMpn2) &
    (%genkcn2 & %nxtcn2 & #HMcn2) & [%γlpn2 #Tpn2] & [%γlcn2 #Tcn2] &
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
  iDestruct "H" as (??????) "(T & #HM & (%Hγlcn2 & %LeLENGlvlcn2 & %EQLENGlvlcn2 &
    %VALkeyvcn2 & %CONDkeyvcn2lb) & Res & NMI & BIGGlvlcn2)".
  iDestruct (NodeTracked'_agree_1 with "Tcn2 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMcn2 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  iDestruct (NodeResource_dup with "Res") as "[Res Res']".
  iDestruct (view_at_mono_2 _ V2' with "Res'") as "Res'"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V2' Res'") as "(_ & _ & #⊒nxtcn2 & (%q3 & cn2↦ & cn2₁↦ & _))".
  wp_read.

  (* Close the invariant *)
  iDestruct ("Hnodes3" with "[BIGGlvlcn2 Res NMI]") as "Hnodes3".
  { repeat iExists _. iFrame "Tcn2 HMcn2 Res BIGGlvlcn2 NMI". done. }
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
  iDestruct "H" as (??????) "(T & #HM & _ & Res & NMI & BIGGlvlcn2)".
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

  (* Close the invariant *)
  iDestruct ("BIGGlvlcn2" with "[Ml4● omol4↦ Lastl4 Hγw4●]") as "BIGGlvlcn2".
  { repeat iExists _. iFrame "Ml4● omol4↦". rewrite omo_insert_r_write_op.
    iFrame "Hγw4● Lastl4 Linkl4". }
  iDestruct ("Hnodes4" with "[Res BIGGlvlcn2 NMI]") as "Hnodes4".
  { repeat iExists _. iFrame "Tcn2 HMcn2 Res BIGGlvlcn2 NMI". done. }
  iMod ("Hclose" with "[Hγr4 Hγkn4 Hγp4 Hγgn4 HkN4 HLP4 HLnode4 Hnodes4]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  iModIntro. wp_pures. destruct (decide (tval4 = 0%Z)) as [->|NEQtval4]; last first.
  { (* Read logically tagged link. Try physical deletion *)
    destruct Htval4 as [EQtval4 | [EQtval4 NEQkeyvcn2ub]]; [done|]. subst tval4.
    rewrite bool_decide_false; [|lia].
    wp_pures. rewrite shift_0. wp_read. wp_pures.
    rewrite -[Z.to_nat 1]/(1%nat). wp_bind (! _)%E.

    (* Inv access to get non-atomic points-to resource *)
    iInv "SInv" as ">H" "Hclose".
    iDestruct "H" as (γkn5 γr5 γp5 γgn5 lb5 ub5 ML5 kN5) "(%nodes5 & %LP5 & %LPN5 & %NG5 & Hγg' & Hγr5 & Hγkn5 & Hγp5 & Hγgn5 &
      HkN5 & Hnodes5 & HLP5 & HLnode5 & #TNG5 & (%VALdom5 & %VALLP5 & %SubLPN5NG5 & %LPl5 & %LTlb5ub5))".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn5 γr5 γp5 γgn5 lb5 ub5 ML5. clear EQgname. iClear "Hγg'".

    iDestruct (ReachableInv_NodeTracked' with "Hγr5 Tpn2") as %γlpn2nodes5.
    iDestruct (big_sepS_elem_of_acc with "Hnodes5") as "[H Hnodes5]"; [exact γlpn2nodes5|].
    iDestruct "H" as (??????) "(T & #HM & (%Hγlpn2 & %LeLENGlvlpn2 & %EQLENGlvlpn2 &
      %VALkeyvpn2 & %CONDkeyvpn2lb) & Res & NMI & BIGGlvlpn2)".
    iDestruct (NodeTracked'_agree_1 with "Tpn2 T") as %<-. iClear "T".
    iDestruct (meta_agree with "HMpn2 HM") as %EQmeta. inversion EQmeta.
    subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

    iDestruct (NodeResource_dup with "Res") as "[Res Res']".
    iDestruct (view_at_mono_2 _ V4 with "Res'") as "Res'"; [solve_lat|].
    iDestruct (view_at_elim with "⊒V4 Res'") as "(_ & _ & #⊒nxtpn2 & (%q5 & _ & pn2₁↦ & _))".
    wp_read.

    (* Close the invariant *)
    iDestruct ("Hnodes5" with "[BIGGlvlpn2 Res NMI]") as "Hnodes5".
    { repeat iExists _. iFrame "Tpn2 HMpn2 Res BIGGlvlpn2 NMI". done. }
    iMod ("Hclose" with "[Hγr5 Hγkn5 Hγp5 Hγgn5 HkN5 HLP5 HLnode5 Hnodes5]") as "_".
    { repeat iExists _. iFrame "∗#%". done. }

    iModIntro. wp_pures. wp_bind (casʳᵉˡ(_,_,_))%E.
    rewrite (_: Z.to_nat (Z.of_nat lvl) = lvl); [|lia].

    (* Inv access to perform CAS *)
    iInv "SInv" as ">H" "Hclose".
    iDestruct "H" as (γkn6 γr6 γp6 γgn6 lb6 ub6 ML6 kN6) "(%nodes6 & %LP6 & %LPN6 & %NG6 & Hγg' & Hγr6 & Hγkn6 & Hγp6 & Hγgn6 &
      HkN6 & Hnodes6 & HLP6 & HLnode6 & #TNG6 & (%VALdom6 & %VALLP6 & %SubLPN6NG6 & %LPl6 & %LTlb6ub6))".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn6 γr6 γp6 γgn6 lb6 ub6 ML6. clear EQgname. iClear "Hγg'".

    iDestruct (ReachableInv_NodeTracked' with "Hγr6 Tpn2") as %γlpn2nodes6.
    iDestruct (big_sepS_delete with "Hnodes6") as "[H Hnodes6]"; [exact γlpn2nodes6|].
    iDestruct "H" as (??????) "(T & #HM & _ & Res & NMI & BIGGlvlpn2)".
    iDestruct (NodeTracked'_agree_1 with "Tpn2 T") as %<-. iClear "T".
    iDestruct (meta_agree with "HMpn2 HM") as %EQmeta. inversion EQmeta.
    subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

    destruct LtLENGlvlpn2lvl as [[[γl6 γsl6] γw6] HGlvlpn2lvl].
    iDestruct (big_sepL_lookup_acc with "BIGGlvlpn2") as "[H BIGGlvlpn2]"; [exact HGlvlpn2lvl|]. simpl.
    iDestruct "H" as (El6 omol6 mol6 Vb6) "(Ml6● & omol6↦ & Hγw6● & #Linkl6 & Lastl6)".
    iDestruct (mono_list_lb_own_get with "Hγw6●") as "#Hγw6◯".
    iDestruct (OmoSnapOmo_get with "Ml6●") as "#Ml6◯".
    iDestruct (OmoAuth_Linearizable with "Ml6●") as %OMO_GOODl6.
    iDestruct (big_sepL_lookup with "⊒nxtpn2") as "⊒Ml60"; [exact HGlvlpn2lvl|]. simpl.

    (* Update OmoEview before acquire read *)
    have keyvkN6 : keyv ∈ dom kN6 by apply VALdom6; lia.
    rewrite elem_of_dom in keyvkN6. destruct keyvkN6 as [x Hx].
    iDestruct (big_sepM_lookup_acc with "HkN6") as "[H HkN6]"; [exact Hx|].
    iDestruct "H" as (?? Ek6 omok6 ? GL6) "([-> %EQlenGL6] & GN & keyv↪γ' & Mkeyv● & H)".
    iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %[<- <-]%pair_inj. iClear "keyv↪γ'".
    iDestruct (OmoEview_update with "Mkeyv● ⊒M ⊒Ml60") as (Ml6) "(Mkeyv● & #⊒Ml6 & M⊢Ml6 & %SubMl6)".
    iMod (HbIncluded_into_persist with "M⊢Ml6") as "#M⊢Ml6".
    iDestruct ("HkN6" with "[GN H Mkeyv●]") as "HkN6".
    { repeat iExists _. iFrame. iFrame "keyv↪γ". done. } clear Hx γkg.

    wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅
      with "[$Ml6● $omol6↦ $⊒Ml6 $⊒V4]"); try done; [solve_ndisj|].
    iIntros (b6 el6 genl6 vl6 Vl6 V6 mol6' omol6' eVl6 eVln6)
      "(Pures & _ & #el6✓eVl6 & #eln6✓eVln6 & Ml6● & #⊒V6 & #⊒Ml6'@V6 & omol6↦ & CASE)".
    iDestruct "Pures" as %(Eqgenl6 & eVl6EV & LeV4V6).
    iDestruct "CASE" as "[(Pures & _) | [Pures Vw6]]".
    { (* Physical deletion failed. Restart the operation from the beginning *)
      iDestruct "Pures" as %(-> & NEqvl6 & -> & Homol6 & eVln6EV & eVln6SYNC).

      (* Close the invariant *)
      iDestruct ("BIGGlvlpn2" with "[Ml6● omol6↦ Hγw6● Lastl6]") as "BIGGlvlpn2".
      { repeat iExists _. iFrame "Ml6● omol6↦". rewrite Homol6 omo_insert_r_write_op.
        iFrame "Hγw6● Lastl6 Linkl6". }
      iDestruct (big_sepS_delete_2 with "[Res BIGGlvlpn2 NMI] Hnodes6") as "Hnodes6".
      { repeat iExists _. iFrame "Tpn2 HMpn2 Res BIGGlvlpn2 NMI". done. }
      iMod ("Hclose" with "[Hγr6 Hγkn6 Hγp6 Hγgn6 HkN6 HLP6 HLnode6 Hnodes6]") as "_".
      { repeat iExists _. iFrame "∗#%". done. }

      iModIntro. wp_if. wp_if. wp_if.
      iApply ("IH1" with "HΦ †lc [PL↦ SL↦ lc↦ lc₁↦ lc₂↦]").
      repeat iExists _. iFrame. iSplitL "lc↦"; [iExists _;iFrame|].
      iSplitL; [iExists _;iFrame|]. iPureIntro. done. }

    (* Physical deletion succeed. Continue operation *)
    iClear "IH1".
    iDestruct "Pures" as %(-> & -> & ->).
    iDestruct "Vw6" as (Vw6 (Eqmol6 & Homol6 & eVln6EV & eVln6SYNC & LeVl6Vw6 & NEqVl6Vw6 &
      NLeV6Vl6 & NEqV4V6 & LeV6Vw6)) "_".

    (* Prove that `keyvpn2 ≠ ub` *)
    destruct (decide (keyvpn2 = ub)) as [->|NEQkeyvpn2ub].
    { rewrite (@decide_False _ (ub ≠ ub)); [|lia].
      iDestruct "Linkl6" as (?) "[EINFO [%Hwr %EV]]".
      rewrite omo_write_op_length Hwr /= in Eqgenl6. inversion Eqgenl6. subst el6. clear Eqgenl6.
      iDestruct (OmoEinfo_agree with "el6✓eVl6 EINFO") as %<-. iClear "EINFO".
      rewrite eVl6EV in EV. inversion EV. }
    rewrite (@decide_True _ (keyvpn2 ≠ ub)); [|lia].

    (* Case analysis: lvl = 0 ∨ lvl ≠ 0 *)
    destruct (decide (lvl = 0)) as [->|NEQlvl0].
    - (* `lvl = 0` case: need to update latest abstract state *)
      rewrite !list_lookup_fmap HGlvlpn2lvl in Hγlpn2. inversion Hγlpn2. subst γlpn2. clear Hγlpn2.
      rewrite !list_lookup_fmap HGlvlcn2lvl in Hγlcn2. inversion Hγlcn2. subst γlcn2. clear Hγlcn2.

      (* Prove that `pn2` is on the latest path from the head *)
      iDestruct "Lastl6" as (elf6 eVlf6 oloc6 tval6) "(#elf6✓eVlf6 & [%LASTelf6 %eVlf6EV] & pn2↪γp)".
      rewrite last_lookup' -omo_write_op_length Eqgenl6 in LASTelf6.
      inversion LASTelf6. subst elf6. clear LASTelf6.
      iDestruct (OmoEinfo_agree with "el6✓eVl6 elf6✓eVlf6") as %<-. iClear "elf6✓eVlf6".
      rewrite eVl6EV /= in eVlf6EV. inversion eVlf6EV. subst oloc6 tval6. clear eVlf6EV. simpl.
      iDestruct (ghost_map_lookup with "Hγp6 pn2↪γp") as %pn2LPN6.
      apply lookup_gset_to_gmap_Some in pn2LPN6 as [pn2LP6%VALLP6 _].
      apply elem_of_list_lookup in pn2LP6 as [idxpn2 Hidxpn2].
      have NZLP6 : length LP6 ≠ 0 by destruct LP6.

      (* Prove that `pn2` is not the last node in the latest path *)
      iDestruct "HLnode6" as "#HLnode6".
      iAssert (⌜ is_Some (LP6 !! (idxpn2 + 1)%nat) ⌝)%I with "[-]" as %[node6 HSidxpn2].
      { apply lookup_lt_Some in Hidxpn2 as LTidxpn2.
        destruct (decide (idxpn2 = length LP6 - 1)) as [->|NEQidxpn2]; last first.
        { iPureIntro. rewrite lookup_lt_is_Some. lia. }

        iDestruct "HLnode6" as (????) "[HMLnode %HLnode]".
        rewrite last_lookup' Hidxpn2 in HLnode. inversion HLnode. subst Lnode. clear HLnode.
        iDestruct (meta_agree with "HMpn2 HMLnode") as %EQmeta. inversion EQmeta. lia. }

      (* Access the invariant for `pn2` on the latest path *)
      (* And obtain the fact that `cn2` follows right after `pn2` *)
      rewrite -{2}(take_drop idxpn2 LP6) (drop_S LP6 pn2); [|done].
      iDestruct (big_sepL_app with "HLP6") as "(HLP6l & HLP & HLP6r)".
      iDestruct ("HLP" $! node6 with "[]") as "H".
      { iPureIntro. rewrite lookup_app_r; [|lia].
        rewrite (_: length (take idxpn2 LP6) + 0 + 1 - length (take idxpn2 LP6) = 1); [|lia].
        simpl. rewrite lookup_drop (_: S idxpn2 + 0 = idxpn2 + 1); [|lia]. done. }
      iDestruct "H" as (????? keyv6 ? linkscn2 ??) "(%&%& #Tpn2' & #Tnode6 & #elf✓eVlf &
        %eVlfEV & _ & Hγw6●' & %LASTelf & PBcn2 & %LASTlinkscn2 & #HMpn2' & #HMnode6 &
        %LTkeyvpn2keyv6 & LLILGel6)".
      iDestruct (NodeTracked'_agree_2 with "Tpn2 Tpn2'") as %<-. iClear "Tpn2'".
      iAssert (⌜ genk = genkpn2 ∧ keyv0 = keyvpn2 ∧ γw = γw6 ⌝)%I
        with "[-]" as %(-> & -> & ->); [|iClear "HMpn2'"].
      { iDestruct "HMpn2'" as (???) "[H %Hγw]". iDestruct (meta_agree with "HMpn2 H") as %EQmeta.
        inversion EQmeta. subst genk keyv0 Vk Glvl nxt. clear EQmeta.
        iPureIntro. split_and!; try done. rewrite list_lookup_fmap HGlvlpn2lvl in Hγw.
        inversion Hγw. done. }
      iDestruct (mono_list_auth_own_agree with "Hγw6● Hγw6●'") as %[_ <-].
      iCombine "Hγw6● Hγw6●'" as "Hγw6●".
      rewrite last_lookup' -omo_write_op_length Eqgenl6 in LASTelf.
      inversion LASTelf. subst elf. clear LASTelf.
      iDestruct (OmoEinfo_agree with "el6✓eVl6 elf✓eVlf") as %<-. iClear "elf✓eVlf".
      rewrite eVl6EV in eVlfEV. inversion eVlfEV. subst node6 tval Vmf. clear eVlfEV.
      iDestruct (NodeTracked'_agree_2 with "Tcn2 Tnode6") as %<-. iClear "Tnode6".
      iAssert (⌜ keyv6 = keyvcn2 ⌝)%I with "[]" as %->; [|iClear "HMnode6"].
      { iDestruct "HMnode6" as (????) "HM".
        iDestruct (meta_agree with "HMcn2 HM") as %EQmeta. inversion EQmeta. done. }

      (* Prove that `cn2` is not the last node in the latest path *)
      iAssert (⌜ is_Some (LP6 !! (idxpn2 + 2)%nat) ⌝)%I with "[-]" as %[node6 HSSidxpn2].
      { apply lookup_lt_Some in HSidxpn2 as LTSidxpn2.
        destruct (decide (idxpn2 = length LP6 - 2)) as [->|NEQidxpn2]; last first.
        { iPureIntro. rewrite lookup_lt_is_Some. lia. }

        iDestruct "HLnode6" as (????) "[HMLnode %HLnode]".
        rewrite (_: length LP6 - 2 + 1 = length LP6 - 1) in HSidxpn2; [|lia].
        rewrite last_lookup' HSidxpn2 in HLnode. inversion HLnode. subst Lnode. clear HLnode.
        iDestruct (meta_agree with "HMcn2 HMLnode") as %EQmeta. inversion EQmeta. lia. }

      (* Access the invariant for `cn2` on the latest path *)
      rewrite {3}(drop_S LP6 cn2 (S idxpn2)); last first.
      { rewrite (_: idxpn2 + 1 = S idxpn2) in HSidxpn2; [done|lia]. }
      iDestruct "HLP6r" as "[HLP6 HLP6r]".
      iDestruct ("HLP6" $! node6 with "[]") as "H".
      { iPureIntro. rewrite lookup_app_r; [|lia].
        rewrite (_: length (take idxpn2 LP6) + 1 + 1 - length (take idxpn2 LP6) = 2); [|lia].
        simpl. rewrite lookup_drop (_: S idxpn2 + 1 = idxpn2 + 2); [|lia]. done. }
      iDestruct "H" as (? γln6 ??? keyvn6 ? linksn6 ??) "(%&%& #Tcn2' & #Tnode6 & #elf✓eVlf &
        %eVlfEV & cn2↪γp & Hγw4●' & %LASTelf & PBnode6 & %LASTlinksn6 & #HMcn2' & #HMnode6 &
        %LTkeyvcn2keyvn6 & LLILGel4)".
      iDestruct (NodeTracked'_agree_2 with "Tcn2 Tcn2'") as %<-. iClear "Tcn2'".
      iAssert (⌜ genk = genkcn2 ∧ keyv0 = keyvcn2 ∧ γw = γw4 ⌝)%I
        with "[-]" as %(-> & -> & ->); [|iClear "HMcn2'"].
      { iDestruct "HMcn2'" as (???) "[HM %Hγw]".
        iDestruct (meta_agree with "HMcn2 HM") as %EQmeta. inversion EQmeta.
        subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".
        rewrite list_lookup_fmap HGlvlcn2lvl in Hγw. inversion Hγw. subst γw. clear Hγw. done. }

      (* Use the fact that logical deletion message should be the last message *)
      iDestruct (ReachableInv_NodeTracked' with "Hγr6 Tcn2") as %γlcn2nodes6.
      destruct (decide (γl4 = γl6)) as [->|NEQγl4γl6].
      { iDestruct (NodeTracked'_agree_1 with "Tpn2 Tcn2") as %<-.
        iDestruct (meta_agree with "HMpn2 HMcn2") as %EQmeta. inversion EQmeta. lia. }
      iDestruct (big_sepS_elem_of_acc _ _ γl4 with "Hnodes6") as "[H Hnodes6]".
      { set_solver +NEQγl4γl6 γlcn2nodes6. }
      iDestruct "H" as (??????) "(T & #HM & _ & Rescn2 & NMIcn2 & BIGGlvlcn2)".
      iDestruct (NodeTracked'_agree_1 with "Tcn2 T") as %<-. iClear "T".
      iDestruct (meta_agree with "HMcn2 HM") as %EQmeta. inversion EQmeta.
      subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

      iDestruct (big_sepL_lookup_acc with "BIGGlvlcn2") as "[H BIGGlvlcn2]"; [exact HGlvlcn2lvl|]. simpl.
      iDestruct "H" as (Ecn2 omocn2 mocn2 Vbcn2) "(Mcn2● & omocn2↦ & Hγw4● & #Linkcn2 & Lastcn2)".
      iDestruct (mono_list_auth_lb_valid with "Hγw4● Hγw4◯") as %[_ PREγw4].
      iDestruct (logical_deletion_last_message with "Mcn2● Linkcn2 el4✓eVl4") as %LASTel4.
      { eapply elem_of_prefix; [|exact PREγw4]. rewrite elem_of_list_lookup. by eexists. }
      { rewrite eVl4EV. done. } { done. }

      iDestruct (mono_list_auth_own_agree with "Hγw4● Hγw4●'") as %[_ <-].
      rewrite LASTel4 in LASTelf. inversion LASTelf. subst elf. clear LASTelf.
      iDestruct (OmoEinfo_agree with "el4✓eVl4 elf✓eVlf") as %<-. iClear "elf✓eVlf".
      rewrite eVl4EV in eVlfEV. inversion eVlfEV. subst oloc4 tval Vmf. clear eVlfEV.

      iDestruct ("BIGGlvlcn2" with "[Mcn2● omocn2↦ Hγw4● Lastcn2]") as "BIGGlvlcn2".
      { repeat iExists _. iFrame. iFrame "Linkcn2". }
      iDestruct ("Hnodes6" with "[Rescn2 BIGGlvlcn2 NMIcn2]") as "Hnodes6".
      { repeat iExists _. iFrame "Tcn2 HMcn2 Rescn2 BIGGlvlcn2 NMIcn2".
        iPureIntro. split_and!; try done; try lia. rewrite !list_lookup_fmap HGlvlcn2lvl. done. }

      (* Update resources for reachability analysis *)
      iDestruct (OmoLt_get_append_w _ _ _ _ _ _ (length El6) with "[Ml6●] el6✓eVl6") as "#el6<eln6".
      { rewrite -lookup_omo_wr_event in Eqgenl6. eapply lookup_omo_event_valid in Eqgenl6; [|done].
        unfold not. intros. subst el6. rewrite lookup_lt_is_Some in Eqgenl6. lia. }
      { rewrite Homol6. iFrame. }
      iPoseProof "Tpn2" as "[Tpn2inner _]". iPoseProof "Tnode6" as "[Tnode6inner _]".
      iDestruct (ShadowedBy_overwrite with "Tpn2inner el6<eln6") as "#el6←eln6".
      iMod (PointedBy_into_PBPersist with "PBcn2") as "#PBcn2".
      iDestruct (ShadowedBy_detach _ _ (Link γl4 el4) with "el6←eln6 PBcn2") as "el4←eln6"; [done|].
      iMod (new_link_to_existing_node with "PBnode6 [] el4←eln6 eln6✓eVln6 [] Tnode6inner")
        as "[PBnode6 #eln6↦ₗnode6]"; [done|by rewrite eVln6EV|].

      (* Get information of messages that we read *)
      rewrite (@decide_True _ (keyvcn2 ≠ ub)); [|lia].
      iDestruct (big_sepL_lookup with "Linkl4") as "H"; [exact Eqgenl4|].
      iDestruct "H" as (???????) "(el4✓eVl4' & [%eVl4EV' _] & _ & _ & HM & _ & (%NZGlvln6 &
        %LeVkn6Vl4 & _) & _ & ⊒el4@Vl4 & EInv⊒el4@Vl4 & _)".
      iDestruct (OmoEinfo_agree with "el4✓eVl4 el4✓eVl4'") as %<-. iClear "el4✓eVl4'".
      rewrite eVl4EV in eVl4EV'. inversion eVl4EV'. subst node' tval Vm. clear eVl4EV'.
      iDestruct "HMnode6" as (genkn6 Vkn6 Glvln6 nxtn6) "HMnode6".
      iAssert (⌜ keyv' = keyvn6 ∧ Vk' = Vkn6 ∧ Glvl' = Glvln6 ⌝)%I
        with "[]" as %(-> & -> & ->); [|iClear "HM"].
      { iDestruct "HM" as (??) "HM".
        iDestruct (meta_agree with "HMnode6 HM") as %EQmeta. inversion EQmeta. done. }

      iDestruct (big_sepL_lookup with "Linkl6") as "H"; [exact Eqgenl6|].
      iDestruct "H" as (???????) "(el6✓eVl6' & [%eVl6EV' _] & _ & _ & HM & _ & (%NZGlvlcn2 &
        %LeVkcn2Vl6 & _) & _ & ⊒el6@Vl6 & EInv⊒el6@Vl6 & _ & LTBOel6 & _)".
      iDestruct (OmoEinfo_agree with "el6✓eVl6 el6✓eVl6'") as %<-. iClear "el6✓eVl6'".
      rewrite eVl6EV in eVl6EV'. inversion eVl6EV'. subst node' tval Vm. clear eVl6EV'.
      iAssert (⌜ keyv' = keyvcn2 ∧ Vk' = Vkcn2 ∧ Glvl' = Glvlcn2 ⌝)%I
        with "[]" as %(-> & -> & ->); [|iClear "HM"].
      { iDestruct "HM" as (??) "HM".
        iDestruct (meta_agree with "HMcn2 HM") as %EQmeta. inversion EQmeta. done. }

      (* Make some ghost updates *)
      iMod (LastLinkInLastGen_update'' _ keyvpn2 _ keyvcn2
        with "HkN6 Hγkn6 el6✓eVl6 Tpn2 [] el6←eln6 ⊒el6@Vl6 [] [] LLILGel6 EInv⊒el6@Vl6") as "H".
      { lia. } { lia. } 2: { rewrite eVl6EV. done. }
      2: { iExists _. iFrame "Tpn2". repeat iExists _. iFrame "HMpn2". } { done. }
      { repeat iExists _. iFrame "HMpn2". } { repeat iExists _. iFrame "HMcn2". }
      iDestruct "H" as "(HkN6 & Hγkn6 & LLILGeln6 & #BIG_EInvSeen1)".

      iMod (LastLinkInLastGen_update'' _ keyvcn2 _ keyvn6
        with "HkN6 Hγkn6 el4✓eVl4 Tcn2 [] el4←eln6 ⊒el4@Vl4 [] [] LLILGel4 EInv⊒el4@Vl4") as "H".
      { lia. } { lia. } 2: { rewrite eVl4EV. done. }
      2: { iExists _. iFrame "Tpn2". repeat iExists _. iFrame "HMpn2". } { lia. }
      { repeat iExists _. iFrame "HMcn2". } { repeat iExists _. iFrame "HMnode6". }
      iDestruct "H" as "(HkN6 & Hγkn6 & LLILGeln6' & #BIG_EInvSeen2)".

      iAssert (∃ V, LinkTrackedByOMO γkn γl6 (length El6) keyvpn2 genkpn2 (bool_decide (keyvpn2 ≠ lb), V) ∗ ⌜ V ⊑ Vw6 ⌝)%I
        with "[-]" as "#LTBOeln6".
      { rewrite (_: Zseq keyvpn2 (keyvcn2 - 1) = keyvpn2 :: Zseq (keyvpn2 + 1) (keyvcn2 - 1)); last first.
        { rewrite (Zseq_split keyvpn2 keyvpn2 (keyvcn2 - 1)); [|lia..].
          rewrite {1}/Zseq (_: Z.to_nat (keyvpn2 - keyvpn2 + 1) = 1); [|lia]. done. }
        iDestruct "LLILGeln6" as "[H _]".
        iDestruct "H" as (GL) "[LLILG %CONDgenkpn2GL]".
        rewrite decide_True in CONDgenkpn2GL; [|lia].
        destruct CONDgenkpn2GL as [CONDlenGL CONDlastGL].

        iDestruct "LTBOel6" as (?) "[LTBOel6 %LeVVl6]".
        have [st Hst] : is_Some (last GL.*2).
        { rewrite last_is_Some. unfold not. intros. destruct GL; try done.
          simpl in CONDlenGL. lia. }
        iDestruct (LastLInkInLastGen_LinkTrackedByOMO with "LLILG") as "#LTBOeln6"; [done|].

        iAssert (∃ st', LinkTrackedByOMO γkn γl6 (length El6) keyvpn2 genkpn2 st')%I
          with "[-]" as (?) "#LTBOeln6'".
        { destruct (decide (genkpn2 = length GL - 1)) as [->|NEQgenkpn2GL].
          { iExists _. iFrame "LTBOeln6". }

          have EQ : genkpn2 = length GL - 2 by lia. subst genkpn2.
          have keyvkN6 : keyvpn2 ∈ dom kN6 by apply VALdom6; lia.
          rewrite elem_of_dom in keyvkN6. destruct keyvkN6 as [x HkN6keyv].

          iDestruct (big_sepM_delete with "HkN6") as "[H HkN6]"; [exact HkN6keyv|].
          iDestruct "H" as (????? GL') "([-> %EQlenGL] & #GNγk & #keyvpn2↪γ & M● & GL● & GLSB & #HBL)".
          iDestruct (mono_list_lb_own_get with "GL●") as "#GL◯".

          iAssert (⌜ GL' = GL ⌝)%I with "[-]" as %->.
          { iDestruct "LLILG" as (??????) "(keyvpn2↪γ' & GNγk' & GL●' & _)".
            iDestruct (ghost_map_elem_agree with "keyvpn2↪γ keyvpn2↪γ'") as %[<- <-]%pair_inj. iClear "keyvpn2↪γ'".
            iDestruct (OmoGname_agree with "GNγk GNγk'") as %<-. iClear "GNγk'".
            iDestruct (mono_list_auth_own_agree with "GL● GL●'") as %[_ ->]. done. }

          have [Vst LASTGL] : ∃ Vst, last GL.*2 = Some (false, Vst) by apply CONDlastGL; lia.
          rewrite LASTGL in Hst. inversion Hst. subst st. clear Hst.

          iAssert (⌜ ∃ γgl st, GL !! (length GL - 1) = Some (γgl, (false, Vst)) ∧
            GL !! (length GL - 2) = Some (γgl, st) ⌝)%I with "[-]" as %(γgl & st & LASTGL' & pLASTGL).
          { have [[γgl st] LASTGL'] : is_Some (last GL) by rewrite last_is_Some; destruct GL.
            rewrite fmap_last LASTGL' in LASTGL. inversion LASTGL. subst st. clear LASTGL.
            rewrite last_lookup' in LASTGL'.

            iDestruct (big_sepL_lookup with "GLSB") as "H"; [exact LASTGL'|].
            iDestruct "H" as (??) "[%EQ Cond]". inversion EQ. subst γgl0 st. clear EQ.
            iEval (rewrite decide_True; [|split; [done|lia]]) in "Cond".
            iDestruct "Cond" as (?) "#IDX".
            iDestruct (mono_list_auth_idx_lookup with "GL● IDX") as %Hlookup.
            rewrite (_: length GL - 1 - 1 = length GL - 2) in Hlookup; [|lia].
            iPureIntro. do 2 eexists. done. }

          iDestruct "LTBOeln6" as (??????) "(keyvpn2↪γ' & GNγk' & IDX & links◯ & %Hi)".
          iDestruct (ghost_map_elem_agree with "keyvpn2↪γ keyvpn2↪γ'") as %[<- <-]%pair_inj. iClear "keyvpn2↪γ'".
          iDestruct (OmoGname_agree with "GNγk GNγk'") as %<-. iClear "GNγk'".
          iDestruct (mono_list_auth_idx_lookup with "GL● IDX") as %Hlookup. iClear "IDX".
          rewrite LASTGL' in Hlookup. inversion Hlookup. subst γgl0. clear Hlookup.

          repeat iExists _. iFrame "keyvpn2↪γ GNγk links◯".
          iDestruct (mono_list_idx_own_get with "GL◯") as "$"; [done|].
          iPureIntro. done. }

        iDestruct (LinkTrackedByOMO_agree with "LTBOeln6' LTBOel6") as %->.
        repeat iExists _. iFrame "LTBOeln6'". iPureIntro. solve_lat. }

      iAssert ([∗ list] keyv'' ∈ Zseq (keyvpn2 + 1) (keyvcn2 - 1),
        ∃ gen V, LinkTrackedByOMO γkn γl6 (length El6) keyv'' gen (false, V) ∗ ⌜ V ⊑ Vw6 ⌝)%I
          with "[-]" as "#LTBO1".
      {  rewrite (_: Zseq keyvpn2 (keyvcn2 - 1) = keyvpn2 :: Zseq (keyvpn2 + 1) (keyvcn2 - 1)); last first.
        { rewrite (Zseq_split keyvpn2 keyvpn2 (keyvcn2 - 1)); [|lia..].
          rewrite {1}/Zseq (_: Z.to_nat (keyvpn2 - keyvpn2 + 1) = 1); [|lia]. done. }
        iDestruct "LLILGeln6" as "[_ H]".
        iApply (big_sepL_impl with "H"). iModIntro. iIntros (idx k Hk) "H".
        iDestruct "H" as (GL) "[H %LASTGLst]".
        apply lookup_Zseq_Some in Hk.
        rewrite decide_False in LASTGLst; [|lia].
        clear Htval2. des. iDestruct (LastLInkInLastGen_LinkTrackedByOMO with "H") as "H"; [done|].
        iExists _,_. iFrame "H". iPureIntro. solve_lat. }

      iAssert ([∗ list] keyv'' ∈ Zseq keyvcn2 (keyvn6 - 1),
        ∃ gen V, LinkTrackedByOMO γkn γl6 (length El6) keyv'' gen (false, V) ∗ ⌜ V ⊑ Vw6 ⌝)%I
          with "[-]" as "#LTBO2".
      { iApply (big_sepL_impl with "LLILGeln6'"). iModIntro. iIntros (idx k Hk) "H".
        iDestruct "H" as (GL) "[H %LASTGLst]".
        apply lookup_Zseq_Some in Hk. clear Htval2.
        destruct (decide (k = keyvcn2)) as [->|NEQk];
        simpl in LASTGLst; des;
        (iDestruct (LastLInkInLastGen_LinkTrackedByOMO with "H") as "H"; [done|]);
        iExists _,_; iFrame "H"; iPureIntro; solve_lat. }

      simpl. iMod (ghost_map_delete with "Hγp6 cn2↪γp") as "Hγp6".
      rewrite -gset_to_gmap_difference_singleton.
      iMod (mono_list_auth_own_update (omo_write_op omol6') with "Hγw6●") as "[[Hγw6● Hγw6●'] #Hγw6◯']".
      { rewrite Homol6 omo_append_w_write_op. by apply prefix_app_r. }

      (* Close the invariant *)
      iDestruct ("BIGGlvlpn2" with "[Ml6● omol6↦ Hγw6● pn2↪γp]") as "BIGGlvlpn2".
      { repeat iExists _. iFrame "Ml6● omol6↦ Hγw6●".
        rewrite Homol6 omo_append_w_write_op (@decide_True _ (keyvpn2 ≠ ub)); [|lia]. iSplitR.
        - iApply big_sepL_snoc. iFrame "Linkl6".
          repeat iExists _. iFrame "eln6✓eVln6". rewrite eVln6EV.
          iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL;
          last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL.
          + iPureIntro. split; [done|]. by left.
          + apply lookup_lt_Some in Eqgenl6 as LTomol6. rewrite -omo_write_op_length in LTomol6.
            rewrite -omo_write_op_length {1}(_: length omol6 = S (length omol6 - 1)); [|lia].
            repeat iExists _. iFrame "Ml6◯ el6✓eVl6". iPureIntro. rewrite eVl6EV. done.
          + simpl. done.
          + repeat iExists _. iFrame "HMnode6".
          + repeat iExists _. iFrame "Tnode6".
          + iPureIntro. split_and!; [done|solve_lat|lia].
          + iPureIntro. lia.
          + iSplit.
            * iExists (length El6). iSplit.
              -- iApply view_at_objective_iff. iApply (OmoEq_get_from_Einfo with "eln6✓eVln6").
              -- iDestruct (view_at_mono_2 _ Vw6 with "⊒Ml6'@V6") as "⊒Ml6'@Vw6"; [solve_lat|].
                 iApply (OmoEview_mono_obj with "⊒Ml6'@Vw6"); set_solver-.
            * repeat iExists _. iFrame "eln6✓eVln6". rewrite eVln6EV.
              iSplit; [done|]. simpl. done.
          + repeat iExists _. iFrame "eln6✓eVln6 Tpn2". rewrite eVln6EV. iSplit; [done|].
            iSplit. { repeat iExists _. iFrame "HMpn2". done. }
            iSplit. { repeat iExists _. iFrame "HMnode6". done. }
            rewrite (Zseq_split keyvpn2 (keyvcn2 - 1) (keyvn6 - 1)); [|lia..].
            rewrite (_: (keyvcn2 - 1 + 1 = keyvcn2)%Z); [|lia].
            iApply big_sepL_app_obj. iFrame "BIG_EInvSeen1 BIG_EInvSeen2".
          + iExists _. iFrame "Tnode6 eln6↦ₗnode6".
          + iFrame "LTBOeln6".
          + destruct (decide (keyvcn2 = keyvpn2 + 1)%Z) as [->|NEQkeyvcn2].
            * iFrame "LTBO2".
            * rewrite (Zseq_split (keyvpn2 + 1) (keyvcn2 - 1) (keyvn6 - 1)); [|lia..].
              rewrite (_: (keyvcn2 - 1 + 1 = keyvcn2)%Z); [|lia].
              iApply big_sepL_app. iFrame "LTBO1 LTBO2".
        - repeat iExists _. iFrame "eln6✓eVln6". iSplitR.
          + iPureIntro. rewrite last_snoc eVln6EV. done.
          + simpl. done. }
      iDestruct (big_sepS_delete_2 with "[Res BIGGlvlpn2 NMI] Hnodes6") as "Hnodes6".
      { repeat iExists _. iFrame "Tpn2 HMpn2 Res BIGGlvlpn2 NMI".
        iPureIntro. split_and!; try done; try lia. rewrite !list_lookup_fmap HGlvlpn2lvl. done. }

      iAssert (LatestPathInternal γkn γr γp γgn pn2 node6)%I
        with "[PBnode6 LLILGeln6 LLILGeln6' Hγw6●']" as "HLP6".
      { repeat iExists _. iFrame "Tpn2 Tnode6 eln6✓eVln6 Hγw6●' PBnode6".
        iSplit. { rewrite eVln6EV. done. } simpl. iSplit; [done|].
        iSplit. { rewrite Homol6 omo_append_w_write_op last_snoc. done. }
        iSplit. { rewrite last_snoc. done. }
        iSplit. { repeat iExists _. iFrame "HMpn2". rewrite list_lookup_fmap HGlvlpn2lvl. done. }
        iSplit. { repeat iExists _. iFrame "HMnode6". }
        iSplit. { iPureIntro. lia. }
        rewrite (Zseq_split keyvpn2 (keyvcn2 - 1) (keyvn6 - 1)); [|lia..].
        rewrite (_: (keyvcn2 - 1 + 1 = keyvcn2)%Z); [|lia].
        clear Htval2. iApply big_sepL_app. iSplitL "LLILGeln6".
        - iApply (big_sepL_impl with "LLILGeln6"). iModIntro.
          iIntros (???) "H". iDestruct "H" as (?) "[H %Pure]".
          iExists _. iFrame "H". iPureIntro. destruct (decide (x = keyvpn2)); [done|].
          des. exists V. split; [done|]. solve_lat.
        - iApply (big_sepL_impl with "LLILGeln6'"). iModIntro.
          iIntros (???) "H". iDestruct "H" as (?) "[H %Pure]".
          iExists _. iFrame "H". iPureIntro.
          apply lookup_Zseq_Some in H as H'. rewrite decide_False; [|lia].
          destruct (decide (x = keyvcn2)) as [->|NEQx];
          des; exists V; (split; [done|]); solve_lat. }

      set LP6' := take (S idxpn2) LP6 ++ drop (S (S idxpn2)) LP6.
      iAssert (LatestPath γkn γr γp γgn LP6')%I with "[HLP6l HLP6 HLP6r]" as "HLP6".
      { iApply big_sepL_app. iSplitR "HLP6r".
        - erewrite take_S_r; [|done]. iApply big_sepL_snoc. iSplitR "HLP6".
          + iApply (big_sepL_impl with "HLP6l"). iModIntro.
            iIntros (i x Hx) "H". iIntros (node' Hnode').
            iApply ("H" $! node' with "[]"). iPureIntro.
            apply lookup_lt_Some in Hx as LTi.
            apply lookup_lt_Some in HSSidxpn2 as LTSSidxpn2.
            rewrite take_length Nat.min_l in LTi; [|lia].

            destruct (decide (i = idxpn2 - 1)) as [->|NEQi].
            * rewrite Nat.sub_add; [|lia].
              rewrite lookup_app_r; [|by rewrite take_length; lia].
              rewrite take_length Nat.min_l; [|lia]. rewrite (_: idxpn2 - idxpn2 = 0); [|lia]. simpl.
              rewrite Nat.sub_add in Hnode'; [|lia].
              rewrite lookup_app_l in Hnode'; [|by rewrite take_length; lia].
              rewrite lookup_take_Some in Hnode'. destruct Hnode' as [Hnode' _].
              rewrite Hidxpn2 in Hnode'. done.
            * rewrite lookup_app_l; [|by rewrite take_length; lia].
              rewrite lookup_app_l in Hnode'; [|by rewrite take_length; lia].
              rewrite lookup_take_Some in Hnode'. destruct Hnode' as [H1 H2].
              rewrite lookup_take_Some. split; [done|]. lia.
          + iIntros (node' Hnode').
            rewrite lookup_app_r in Hnode'; [|by rewrite !take_length;lia].
            apply lookup_lt_Some in HSSidxpn2 as LTSSidxpn2.
            rewrite (_: length (take idxpn2 LP6) + 1 - length (take (S idxpn2) LP6) = 0)
              in Hnode'; [|by rewrite !take_length;lia].
            rewrite lookup_drop (_: S (S idxpn2) + 0 = idxpn2 + 2) in Hnode'; [|lia].
            rewrite HSSidxpn2 in Hnode'. inversion Hnode'. subst node'. clear Hnode'. done.
        - iApply (big_sepL_impl with "HLP6r"). iModIntro.
          iIntros (i x Hx) "H". iIntros (node' Hnode').
          iApply ("H" $! node' with "[]"). iPureIntro.
          rewrite lookup_app_r; [|lia].
          rewrite (_: length (take idxpn2 LP6) + S (S i) + 1 - length (take idxpn2 LP6)
                      = S (S (i + 1))); [|lia].
          rewrite lookup_app_r in Hnode'; [|lia].
          rewrite (_: length (take (S idxpn2) LP6) + i + 1 - length (take (S idxpn2) LP6)
                      = i + 1) in Hnode'; [|lia].
          simpl. rewrite lookup_drop. rewrite lookup_drop in Hnode'.
          rewrite (_: S idxpn2 + S (i + 1) = S (S idxpn2) + (i + 1)); [|lia]. done. }

      iMod ("Hclose" with "[Hγr6 Hγgn6 HkN6 Hγkn6 Hγp6 Hnodes6 HLP6]") as "_".
      { repeat iExists _. iFrame "Hγg Hγr6 Hγgn6 HkN6 Hγkn6 Hnodes6 Hγp6 HLP6 TNG6". iSplitL.
        - iDestruct "HLnode6" as (????) "[HM %LAST]".
          repeat iExists _. iFrame "HM". iPureIntro.
          rewrite -(take_drop (S (S idxpn2)) LP6) last_app in LAST.
          apply lookup_lt_Some in HSSidxpn2 as LTSSidxpn2.
          rewrite (_: idxpn2 + 2 = S (S idxpn2)) in LTSSidxpn2; [|lia].
          have [x Hx] : is_Some (last (drop (S (S idxpn2)) LP6)).
          { rewrite last_is_Some. unfold not. intro H.
            apply (f_equal length) in H. rewrite drop_length /= in H. lia. }
          rewrite Hx in LAST. inversion LAST. subst x. clear LAST.
          rewrite last_app Hx. done.
        - iPureIntro. split_and!; try done.
          + rewrite /LP_valid. intros node IN.
            have IN' : node ∈ LPN6 by set_solver +IN.
            apply VALLP6 in IN'. rewrite -(take_drop (S (S idxpn2)) LP6) in IN'.
            erewrite take_S_r in IN'; last first.
            { rewrite (_: S idxpn2 = idxpn2 + 1); [done|lia]. }
            clear -IN IN'. simplify_list_eq. set_solver.
          + set_solver +SubLPN6NG6.
          + rewrite lookup_app_l; [|by rewrite take_length; lia].
            rewrite lookup_take_Some. split; [done|]. lia. }

      (* Resource cleanup *)
      iClear "HLnode6 Tnode6 HMnode6 Linkcn2 el6<eln6 Tpn2inner el6←eln6 PBcn2 el4←eln6".
      iClear "Tnode6inner eln6↦ₗnode6 ⊒el4@Vl4 EInv⊒el4@Vl4 LTBOel6 BIG_EInvSeen1 BIG_EInvSeen2".
      iClear "⊒el6@Vl6 EInv⊒el6@Vl6 LTBOeln6 LTBO1 LTBO2 Hγw6◯' IH2".

      iModIntro. wp_pures. rewrite shift_0 -[Z.to_nat 1]/(1%nat). wp_bind (!ᵃᶜ _)%E.

      (* Inv access *)
      iInv "SInv" as ">H" "Hclose".
      iDestruct "H" as (γkn7 γr7 γp7 γgn7 lb7 ub7 ML7 kN7) "(%nodes7 & %LP7 & %LPN7 & %NG7 & Hγg' & Hγr7 & Hγkn7 & Hγp7 & Hγgn7 &
        HkN7 & Hnodes7 & HLP7 & HLnode7 & #TNG7 & (%VALdom7 & %VALLP7 & %SubLPN7NG7 & %LPl7 & %LTlb7ub7))".
      iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
      subst γkn7 γr7 γp7 γgn7 lb7 ub7 ML7. clear EQgname. iClear "Hγg'".

      iDestruct (ReachableInv_NodeTracked' with "Hγr7 Tpn2") as %γlpn2nodes7.
      iDestruct (big_sepS_elem_of_acc with "Hnodes7") as "[H Hnodes7]"; [exact γlpn2nodes7|].
      iDestruct "H" as (??????) "(T & #HM & _ & Res & NMI & BIGGlvlpn2)".
      iDestruct (NodeTracked'_agree_1 with "Tpn2 T") as %<-. iClear "T".
      iDestruct (meta_agree with "HMpn2 HM") as %EQmeta. inversion EQmeta.
      subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

      iDestruct (big_sepL_lookup_acc with "BIGGlvlpn2") as "[H BIGGlvlpn2]"; [exact HGlvlpn2lvl|]. simpl.
      iDestruct "H" as (El7 omol7 mol7 Vb7) "(Ml7● & omol7↦ & Hγw6● & #Linkl7 & Lastl7)".
      iDestruct (mono_list_lb_own_get with "Hγw6●") as "#Hγw6◯''".
      iDestruct (OmoSnapOmo_get with "Ml7●") as "#Ml7◯".
      rewrite shift_0.

      wp_apply (append_only_loc_acquire_read with "[$Ml7● $omol7↦ $⊒Ml6 $⊒V6]"); [solve_ndisj|].
      iIntros (el7 genl7 vl7 Vl7 V7 eVl7 eVln7)
        "(Pures & Ml7● & _ & #UBl7 & #el7✓eVl7 & _ & #el7=eln7 & #⊒V7 & #⊒Ml6'@V7 & omol7↦)".
      iDestruct "Pures" as %(Eqgenl7 & eVl7EV & LeV6Vl7V7 & eVln7EV & eVln47YNC).

      (* Get information of what we've just read *)
      rewrite (@decide_True _ (keyvpn2 ≠ ub)); [|lia].
      iDestruct (big_sepL_lookup with "Linkl7") as "H"; [exact Eqgenl7|].
      iDestruct "H" as (? node7 tval7 Vm7 keyvnode7 Vknode7 Glvlnode7) "(el7✓eVl7' & [%eVl7EV' %Htval7] &
        _ & _ & HMnode7 & Tnode7 & (%LTlvlGlvlnode7 & %LeVknode7Vl7 & _) & %LTkeyvpn2keyvnode7 & _ & _ & el7↦ₗnode7 & _)".
      iDestruct (OmoEinfo_agree with "el7✓eVl7 el7✓eVl7'") as %<-. iClear "el7✓eVl7'".
      rewrite eVl7EV in eVl7EV'. inversion eVl7EV'. subst vl7 Vm7. clear eVl7EV'.

      (* Close the invariant *)
      iDestruct ("BIGGlvlpn2" with "[Ml7● omol7↦ Hγw6● Lastl7]") as "BIGGlvlpn2".
      { repeat iExists _. rewrite shift_0. iFrame "Ml7● omol7↦".
        rewrite omo_insert_r_write_op (@decide_True _ (keyvpn2 ≠ ub)); [|lia].
        iFrame "Hγw6● Lastl7 Linkl7". }
      iDestruct ("Hnodes7" with "[Res BIGGlvlpn2 NMI]") as "Hnodes7".
      { repeat iExists _. iFrame "Tpn2 HMpn2 Res BIGGlvlpn2 NMI".
        iPureIntro. split_and!; try done; try lia. rewrite !list_lookup_fmap HGlvlpn2lvl. done. }
      iMod ("Hclose" with "[Hγr7 Hγkn7 Hγp7 Hγgn7 HkN7 HLP7 HLnode7 Hnodes7]") as "_".
      { repeat iExists _. iFrame "∗#%". done. }

      iModIntro. wp_op. wp_write.

      (* Prepare loop invariant *)
      iAssert (FindLoopInv2 γr γgn γh γkeyv pvl1 keyv ML lc 0 V2 M)%I
        with "[lc↦ lc₁↦ lc₂↦]" as "LInv'".
      { repeat iExists _. iFrame. iFrame "⊒V7". iSplit; [|iPureIntro;solve_lat].
        repeat iExists _. iFrame "HMnode7 Tnode7". iSplit; last iSplit; last iSplit.
        - repeat iExists _. iFrame "HMpn2".
        - repeat iExists _. iFrame "Tpn2".
        - iPureIntro. split_and!; try done; [lia|solve_lat|solve_lat|].
          rewrite lookup_lt_is_Some. done.
        - iDestruct "LInv" as (p) "LInv". simpl.
          iDestruct "LInv" as (??????????) "((%Hlih & %EQLenPLz & %Hlip & %Hlif & %Hzp & %Hzf & %LTzpkeyv & %LTzfkeyvcn2 & %eVlfEV) &
            Tpn2' & lif✓eVlf & OPph & PATH✓ & lif↦ₗcn2 & Thn & Alive & CASEML & BIG1 & BIG2 & BIG3 & %INCR & BIG4 & CON & BIG5)".
          iDestruct (NodeTracked'_agree_2 with "Tpn2 Tpn2'") as %->. iClear "Tpn2'".
          rewrite last_lookup' Hlip in Hlif. inversion Hlif. subst lif. clear Hlif.
          have NZp : length p ≠ 0 by destruct p.
          set lin := Link lip.(node) el7.
          iExists (take (length p - 1) p ++ [lin]).
          rewrite app_length take_length /= Nat.add_sub Nat.min_l; [|lia].

          destruct (decide (length p = 1)) as [EQlenp|NEQlenp].
          + rewrite EQlenp /= Hlih in Hlip. inversion Hlip. subst lip. clear Hlip.
            iDestruct (NodeTracked'_agree_1 with "Tpn2 Thn") as %<-. iClear "Thn".

            iPoseProof "Tpn2" as "[Tpn2inner _]".
            iDestruct (OldestPath_get_from_NodeTracked with "Tpn2inner") as (oppn2) "OPpn2".
            iExists [keyvpn2],lin,lin,lin,keyvpn2,keyvpn2,eVl7. iExists pn2,tval7,oppn2.

            iFrame "Tpn2 el7✓eVl7 OPpn2 Alive CASEML el7↦ₗnode7". rewrite EQlenp /=.
            iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL.
            * iPureIntro. rewrite eVl7EV. split_and!; try done.
            * iApply (PathConsistency_get_from_OldestPath with "OPpn2"). done.
            * iSplit; [|done]. repeat iExists _. iFrame "Tpn2". iSplit.
              -- repeat iExists _. iFrame "HMpn2". iPureIntro. rewrite !list_lookup_fmap HGlvlpn2lvl. done.
              -- iDestruct (mono_list_idx_own_get with "Hγw6◯''") as "IDX"; [exact Eqgenl7|]. iFrame "IDX".
            * iSplit; [|done]. repeat iExists _. iFrame "el7✓eVl7". iPureIntro. rewrite eVl7EV. split; [done|]. solve_lat.
            * iSplit; [|done]. repeat iExists _. iFrame "M⊢Ml6 UBl7".
            * iPureIntro. intros. destruct i,i'; try done. lia.
            * iSplit; [|done]. iExists _. iFrame "Tpn2". repeat iExists _. iFrame "HMpn2".
            * iIntros (?????). destruct i; [|done]. done.
            * done.
          + iAssert (⌜ zp = keyvpn2 ⌝)%I with "[]" as %->.
            { iDestruct (big_sepL2_lookup with "BIG4") as "H"; [exact Hlip|exact Hzp|].
              iDestruct "H" as (?) "[T (%&%&%&%& HM)]".
              iDestruct (NodeTracked'_agree_1 with "Tpn2 T") as %<-. iClear "T".
              iDestruct (meta_agree with "HMpn2 HM") as %EQmeta. inversion EQmeta. done. }

            iExists (take (length p - 1) Lz ++ [keyvpn2]),lih,lin,lin,keyvpn2,keyvpn2,eVl7. iExists hn,_,_.
            iFrame "Tpn2 el7✓eVl7 OPph Thn CASEML Alive el7↦ₗnode7".
            iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL.
            * iPureIntro. rewrite !app_length !last_snoc /= !take_length Nat.min_l; [|lia]. rewrite Nat.min_l; [|lia]. split_and!; try done.
              -- rewrite lookup_app_l; [|by rewrite take_length;lia]. rewrite lookup_take_Some. split; [done|]. lia.
              -- rewrite {1}(_: length p - 1 = length (take (length p - 1) p)); [|by rewrite take_length;lia].
                 rewrite lookup_app_1_eq. done.
              -- rewrite {1}(_: length p - 1 = length (take (length p - 1) Lz)); [|by rewrite take_length;lia].
                 rewrite lookup_app_1_eq. done.
              -- rewrite eVl7EV. done.
            * iDestruct (PathConsistency_mono _ _ (ph ++ take (length p - 1) p) with "PATH✓") as "PATH✓'".
              { by apply prefix_app, prefix_take. }
              { unfold not. intros H. apply (f_equal length) in H. rewrite app_length take_length /= in H. lia. }
              rewrite (_: ph ++ take (length p - 1) p ++ [lin] = (ph ++ take (length p - 1) p) ++ [lin]); [|by simplify_list_eq].

              have [x Hx] : is_Some (last (ph ++ take (length p - 1) p)).
              { rewrite last_is_Some. unfold not. intros H. apply (f_equal length) in H.
                rewrite app_length take_length /= in H. lia. }

              iApply (PathConsistency_snoc with "PATH✓' []"); [done|].
              iDestruct "PATH✓" as "[_ H]".
              iDestruct ("H" $! (length (ph ++ take (length p - 1) p) - 1) x lip with "[]") as "H'".
              { iPureIntro. rewrite app_length take_length Nat.min_l; [|lia].
                rewrite lookup_app_r; [|lia]. rewrite lookup_app_r; [|lia].
                rewrite last_lookup' app_length lookup_app_r take_length in Hx; [|lia].
                rewrite Nat.min_l in Hx; [|lia]. rewrite lookup_take_Some in Hx. destruct Hx as [Hx LT].
                split; [done|]. rewrite (_: length ph + (length p - 1) - 1 + 1 - length ph = length p - 1); [|lia]. done. }
              iFrame "H'".
            * rewrite -{2}(take_drop (length p - 1) p). iDestruct (big_sepL_app with "BIG1") as "[BIG1' _]".
              iApply big_sepL_app. iFrame "BIG1'". iApply big_sepL_singleton.
              repeat iExists _. iFrame "Tpn2". iSplit.
              -- repeat iExists _. iFrame "HMpn2". iPureIntro. rewrite !list_lookup_fmap !HGlvlpn2lvl. done.
              -- iDestruct (mono_list_idx_own_get with "Hγw6◯''") as "IDX"; [exact Eqgenl7|]. iFrame "IDX".
            * rewrite -{3}(take_drop (length p - 1) p). iDestruct (big_sepL_app with "BIG2") as "[BIG2' _]".
              iApply big_sepL_app. iSplit.
              -- iApply (big_sepL_impl with "BIG2'"). iModIntro. iIntros (???) "H".
                 iDestruct "H" as (???) "[H [%EV %LE]]". repeat iExists _. iFrame "H".
                 iPureIntro. split; [done|]. solve_lat.
              -- iApply big_sepL_singleton. repeat iExists _. iFrame "el7✓eVl7".
                 iPureIntro. rewrite eVl7EV. split; [done|]. solve_lat.
            * rewrite -{4}(take_drop (length p - 1) p). iDestruct (big_sepL_app with "BIG3") as "[BIG3' _]".
              iApply big_sepL_app. iFrame "BIG3'". iApply big_sepL_singleton.
              repeat iExists _. iFrame "M⊢Ml6 UBl7".
            * iPureIntro. rewrite (_: take (length p - 1) Lz ++ [keyvpn2] = Lz); [done|].
              rewrite -{2}(take_drop (length p - 1) Lz).
              rewrite (drop_S Lz keyvpn2 (length p - 1)); [|done].
              rewrite drop_ge; [|lia]. done.
            * rewrite -{5}(take_drop (length p - 1) p) -{1}(take_drop (length p - 1) Lz).
              iDestruct (big_sepL2_app_inv with "BIG4") as "[BIG4' _]". { left. rewrite !take_length. lia. }
              iApply big_sepL2_snoc. iFrame "BIG4'". iExists _. iFrame "Tpn2".
              repeat iExists _. iFrame "HMpn2".
            * iIntros (i li li' Hi HSi). destruct (le_lt_dec (length (take (length p - 1) p)) (i + 1)) as [LE|LT].
              -- apply lookup_lt_Some in HSi as LTSi. rewrite app_length /= in LTSi.
                 have EQi : i = length p - 2 by rewrite take_length in LE,LTSi; lia. subst i.
                 rewrite lookup_app_l in Hi; [|lia]. rewrite lookup_take_Some in Hi. destruct Hi as [Hi _].
                 rewrite (_: length p - 2 + 1 = length (take (length p - 1) p)) in HSi; [|by rewrite take_length; lia].
                 rewrite lookup_app_1_eq in HSi. inversion HSi. subst li'. clear HSi.
                 iApply ("CON" $! (length p - 2) li lip with "[] []"); [done|].
                 iPureIntro. rewrite (_: length p - 2 + 1 = length p - 1); [|lia]. done.
              -- rewrite lookup_app_l in Hi; [|lia]. rewrite lookup_app_l in HSi; [|lia].
                 rewrite lookup_take_Some in Hi. destruct Hi as [Hi _].
                 rewrite lookup_take_Some in HSi. destruct HSi as [HSi _].
                 iApply ("CON" $! i li li' with "[] []"); done.
            * iClear "#". rewrite drop_ge; [simpl;done|].
              rewrite app_length take_length /=. lia. }

      iApply ("IH3" with "HΦ †lc PL↦ SL↦ pn1₁↦ LInv'").
    - (* `lvl ≠ 0` case is easy to prove *)
      iAssert (⎡mono_list_auth_own γw6 (1/2)%Qp (omo_write_op omol6)⎤)%I with "[Lastl6]" as "Hγw6●'".
      { rewrite (_: lvl = S (lvl - 1)); [|lia]. done. }
      iCombine "Hγw6● Hγw6●'" as "Hγw6●".

      iMod (mono_list_auth_own_update (omo_write_op omol6') with "Hγw6●") as "[[Hγw6● Hγw6●'] #Hγw6◯']".
      { rewrite Homol6 omo_append_w_write_op. by apply prefix_app_r. }

      iDestruct ("BIGGlvlpn2" with "[Ml6● omol6↦ Hγw6● Hγw6●']") as "BIGGlvlpn2".
      { repeat iExists _. iFrame "Ml6● omol6↦ Hγw6●". iSplitR; last first.
        { rewrite (_: lvl = S (lvl - 1)); [|lia]. done. }
        rewrite Homol6 omo_append_w_write_op (@decide_True _ (keyvpn2 ≠ ub)); [|lia].
        iApply big_sepL_snoc. iFrame "Linkl6".

        rewrite (@decide_True _ (keyvcn2 ≠ ub)); [|lia].
        iDestruct (big_sepL_lookup with "Linkl4") as "H"; [exact Eqgenl4|].
        iDestruct "H" as (? node4 ?????) "(el4✓eVl4' & [%EV _] & _ & _ & HMnode4 & Tnode4 &
          (%LTlvlGlvl' & %LeVk'Vl4 & %LEkeyvcn2keyv'0) & _)".
        iDestruct (OmoEinfo_agree with "el4✓eVl4 el4✓eVl4'") as %<-. iClear "el4✓eVl4'".
        rewrite eVl4EV in EV. inversion EV. subst oloc4 tval Vm. clear EV.

        repeat iExists _. iFrame "eln6✓eVln6 HMnode4 Tnode4".
        rewrite eVln6EV. iSplit. { iPureIntro. split; [done|]. by left. }
        iSplitR; last iSplit; last iSplit.
        - apply lookup_lt_Some in Eqgenl6 as LTomol6.
          rewrite {1}(_: length (omo_write_op omol6) = S (length (omo_write_op omol6) - 1)); [|lia].
          repeat iExists _. iFrame "Ml6◯ el6✓eVl6". iPureIntro.
          rewrite eVl6EV -omo_write_op_length. done.
        - iEval (rewrite decide_False; [|lia]). done.
        - iPureIntro. split_and!; try done; [solve_lat|]. lia.
        - rewrite (_: lvl = S (lvl - 1)); [|lia]. done. }
      iDestruct (big_sepS_delete_2 with "[Res BIGGlvlpn2 NMI] Hnodes6") as "Hnodes6".
      { repeat iExists _. iFrame "Tpn2 HMpn2 Res BIGGlvlpn2 NMI". done. }
      iMod ("Hclose" with "[Hγr6 Hγkn6 Hγp6 Hγgn6 HkN6 HLP6 HLnode6 Hnodes6]") as "_".
      { repeat iExists _. iFrame "∗#%". done. }

      iModIntro. wp_pures. wp_bind (!ᵃᶜ _)%E.
      rewrite -[Z.to_nat 1]/(1%nat) (_: Z.to_nat (Z.of_nat lvl) = lvl); [|lia].

      (* Inv access *)
      iInv "SInv" as ">H" "Hclose".
      iDestruct "H" as (γkn7 γr7 γp7 γgn7 lb7 ub7 ML7 kN7) "(%nodes7 & %LP7 & %LPN7 & %NG7 & Hγg' & Hγr7 & Hγkn7 & Hγp7 & Hγgn7 &
        HkN7 & Hnodes7 & HLP7 & HLnode7 & #TNG7 & (%VALdom7 & %VALLP7 & %SubLPN7NG7 & %LPl7 & %LTlb7ub7))".
      iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
      subst γkn7 γr7 γp7 γgn7 lb7 ub7 ML7. clear EQgname. iClear "Hγg'".

      iDestruct (ReachableInv_NodeTracked' with "Hγr7 Tpn2") as %γlpn2nodes7.
      iDestruct (big_sepS_elem_of_acc with "Hnodes7") as "[H Hnodes7]"; [exact γlpn2nodes7|].
      iDestruct "H" as (??????) "(T & #HM & _ & Res & NMI & BIGGlvlpn2)".
      iDestruct (NodeTracked'_agree_1 with "Tpn2 T") as %<-. iClear "T".
      iDestruct (meta_agree with "HMpn2 HM") as %EQmeta. inversion EQmeta.
      subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

      iDestruct (big_sepL_lookup_acc with "BIGGlvlpn2") as "[H BIGGlvlpn2]"; [exact HGlvlpn2lvl|]. simpl.
      iDestruct "H" as (El7 omol7 mol7 Vb7) "(Ml7● & omol7↦ & Hγw6● & #Linkl7 & Lastl7)".
      iDestruct (mono_list_lb_own_get with "Hγw6●") as "#Hγw6◯''".
      iDestruct (OmoSnapOmo_get with "Ml7●") as "#Ml7◯".

      wp_apply (append_only_loc_acquire_read with "[$Ml7● $omol7↦ $⊒Ml6 $⊒V6]"); [solve_ndisj|].
      iIntros (el7 genl7 vl7 Vl7 V7 eVl7 eVln7)
        "(Pures & Ml7● & _ & #UBl7 & #el7✓eVl7 & _ & #el7=eln7 & #⊒V7 & #⊒Ml6'@V7 & omol7↦)".
      iDestruct "Pures" as %(Eqgenl7 & eVl7EV & LeV6Vl7V7 & eVln7EV & eVln47YNC).

      (* Get information of what we've just read *)
      rewrite (@decide_True _ (keyvpn2 ≠ ub)); [|lia].
      iDestruct (big_sepL_lookup with "Linkl7") as "H"; [exact Eqgenl7|].
      iDestruct "H" as (? node7 tval7 Vm7 keyvnode7 Vknode7 Glvlnode7) "(el7✓eVl7' & [%eVl7EV' %Htval7] &
        _ & _ & HMnode7 & Tnode7 & (%LTlvlGlvlnode7 & %LeVknode7Vl7 & %LEkeyvpn2keyvnode7) & _)".
      iDestruct (OmoEinfo_agree with "el7✓eVl7 el7✓eVl7'") as %<-. iClear "el7✓eVl7'".
      rewrite eVl7EV in eVl7EV'. inversion eVl7EV'. subst vl7 Vm7. clear eVl7EV'.

      (* Close the invariant *)
      iDestruct ("BIGGlvlpn2" with "[Ml7● omol7↦ Hγw6● Lastl7]") as "BIGGlvlpn2".
      { repeat iExists _. iFrame "Ml7● omol7↦".
        rewrite omo_insert_r_write_op (@decide_True _ (keyvpn2 ≠ ub)); [|lia].
        iFrame "Hγw6● Lastl7 Linkl7". }
      iDestruct ("Hnodes7" with "[Res BIGGlvlpn2 NMI]") as "Hnodes7".
      { repeat iExists _. iFrame "Tpn2 HMpn2 Res BIGGlvlpn2 NMI". done. }
      iMod ("Hclose" with "[Hγr7 Hγkn7 Hγp7 Hγgn7 HkN7 HLP7 HLnode7 Hnodes7]") as "_".
      { repeat iExists _. iFrame "∗#%". done. }

      iModIntro. wp_op. wp_write.

      (* Prepare loop invariant *)
      iAssert (FindLoopInv2 γr γgn γh γkeyv pvl1 keyv ML lc lvl V2 M)%I
        with "[lc↦ lc₁↦ lc₂↦]" as "LInv'".
      { repeat iExists _. iFrame. iFrame "⊒V7". iSplit; [|iPureIntro;solve_lat].
        repeat iExists _. iFrame "HMnode7 Tnode7".
        iSplit; last iSplit; last iSplit.
        - repeat iExists _. iFrame "HMpn2".
        - repeat iExists _. iFrame "Tpn2".
        - iPureIntro. split_and!; try done; [solve_lat|solve_lat|].
          rewrite lookup_lt_is_Some. done.
        - rewrite (@decide_False _ (lvl = 0)); [|lia]. iFrame "LInv". }

      iApply ("IH3" with "HΦ †lc PL↦ SL↦ pn1₁↦ LInv'"). }

  (* We've just read a link with tag = 0 *)
  clear Htval4. simpl. wp_pures. rewrite shift_0. wp_read. wp_pures.
  have [LTkeyvcn2keyv|LEkeyvkeyvcn2] : (keyvcn2 < keyv ∨ keyv ≤ keyvcn2)%Z by lia.
  { (* Continue traversing *)
    rewrite bool_decide_true; [|lia]. wp_pures. rewrite shift_0. wp_write.
    wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.

    (* Get information of the link we've previously read *)
    rewrite (@decide_True _ (keyvcn2 ≠ ub)); [|lia].
    iDestruct (big_sepL_lookup with "Linkl4") as "H"; [exact Eqgenl4|].
    iDestruct "H" as (? node4 ?? keyvn4 Vkn4 Glvln4) "(el4✓eVl4' & [%eVl4EV' _] & _ & _ & HMn4 & Tn4 &
      (%LTlvlGlvln4 & %LeVkn4Vl4 & %LEkeyvcn2keyvn4) & Hlvl)".
    iDestruct (OmoEinfo_agree with "el4✓eVl4 el4✓eVl4'") as %<-. iClear "el4✓eVl4'".
    rewrite eVl4EV in eVl4EV'. inversion eVl4EV'. subst oloc4 tval Vm. clear eVl4EV'.

    (* Prepare loop invariant *)
    iAssert (FindLoopInv2 γr γgn γh γkeyv pvl1 keyv ML lc lvl V2 M)%I
      with "[lc↦ lc₁↦ lc₂↦]" as "LInv'".
    { repeat iExists _. iFrame. iFrame "⊒V4". iSplit; [|solve_lat].
      repeat iExists _. iFrame "HMn4 Tn4".
      iSplit. { repeat iExists _. iFrame "HMcn2". }
      iSplit. { repeat iExists _. iFrame "Tcn2". }
      iSplit.
      { iPureIntro. split_and!; try done; [solve_lat|solve_lat|].
        rewrite lookup_lt_is_Some. done. }
      destruct (decide (lvl = 0)) as [->|NEQlvl0].
      - iDestruct "LInv" as (p) "LInv".
        iDestruct "LInv" as (??????????) "((%Hlih & %EQLenPLz & %Hlip & %Hlif & %Hzp & %Hzf & %LTzpkeyv & %LTzfkeyvcn2 & %eVlfEV) &
          Tpn2' & lif✓eVlf & OPph & PATH✓ & lif↦ₗcn2 & Thn & Alive & CASEML & BIG1 & BIG2 & BIG3 & %INCR & BIG4 & CON & BIG5)".
        iDestruct (NodeTracked'_agree_2 with "Tpn2 Tpn2'") as %->. iClear "Tpn2'".
        iDestruct "lif↦ₗcn2" as (?) "[Tcn2' lif↦ₗcn2]".
        iDestruct (NodeTracked'_agree_2 with "Tcn2 Tcn2'") as %<-. iClear "Tcn2'".
        rewrite last_lookup' Hlip in Hlif. inversion Hlif. subst lip. clear Hlif.
        rewrite last_lookup' -EQLenPLz Hzp in Hzf. inversion Hzf. subst zp. clear Hzf.
        rewrite !list_lookup_fmap HGlvlcn2lvl in Hγlcn2. inversion Hγlcn2. subst γlcn2. clear Hγlcn2.
        have NZp : length p ≠ 0 by destruct p.

        iDestruct "Hlvl" as "(%LTkeyvcn2keyvn4 & _ & _ & lin↦ₗnode4 & _)".
        iAssert (⌜ zf = keyvpn2 ⌝)%I with "[]" as %->.
        { iDestruct (big_sepL2_lookup with "BIG4") as "H"; [exact Hlip|exact Hzp|].
          iDestruct "H" as (?) "[T (%&%&%&%& HM)]".
          iDestruct (NodeTracked'_agree_1 with "Tpn2 T") as %<-. iClear "T".
          iDestruct (meta_agree with "HMpn2 HM") as %EQmeta. inversion EQmeta. done. }

        set lin := Link γl4 el4.
        iExists (p ++ [lin]). iExists (Lz ++ [keyvcn2]),lih,lin,lin,keyvcn2,keyvcn2,eVl4. iExists hn,0%Z,ph.
        iFrame "Tcn2 el4✓eVl4 OPph Thn Alive CASEML lin↦ₗnode4".
        iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL.
        + iPureIntro. rewrite !app_length !last_snoc eVl4EV Nat.add_sub lookup_app_1_eq EQLenPLz lookup_app_1_eq /=.
          split_and!; try done. rewrite lookup_app_l; [done|]. lia.
        + rewrite (_: ph ++ p ++ [lin] = (ph ++ p) ++ [lin]); [|by simplify_list_eq].
          iApply (PathConsistency_snoc with "PATH✓ []").
          * rewrite last_app last_lookup' Hlip. done.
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
               rewrite Hzp in H. inversion H. subst z. clear H. lia.
            -- have ? : (z < keyvpn2)%Z by eapply INCR; try done; lia. lia.
          * rewrite lookup_app_l in H; [|lia]. rewrite lookup_app_l in H0; [|lia].
            eapply INCR; try done.
        + iApply big_sepL2_snoc. iFrame "BIG4". repeat iExists _. iFrame "Tcn2".
          repeat iExists _. iFrame "HMcn2".
        + iIntros (i li li' Hi HSi). apply lookup_lt_Some in HSi as LTSi. rewrite app_length /= in LTSi.
          destruct (le_lt_dec (length p) (i + 1)) as [LE|LT].
          * have EQi : i = length p - 1 by lia. subst i.
            rewrite Nat.sub_add in HSi; [|lia]. rewrite lookup_app_1_eq in HSi. inversion HSi. subst li'. clear HSi.
            rewrite lookup_app_l in Hi; [|lia]. rewrite Hlip in Hi. inversion Hi. subst li. clear Hi.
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

    iApply ("IH3" with "HΦ †lc PL↦ SL↦ pn1₁↦ LInv'"). }

  (* Finish traversing on this level *)
  iClear "IH1 IH3". rewrite bool_decide_false; [|lia].
  wp_pures. rewrite shift_0. wp_read.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_pures.

  rewrite -{5}(take_drop lvl pvl1). rewrite -{2}(take_drop lvl svl1).
  rewrite !own_loc_na_vec_app !take_length Nat.min_l; [|lia]. rewrite Nat.min_l; [|lia].
  iDestruct "PL↦" as "[PL↦l PL↦r]". iDestruct "SL↦" as "[SL↦l SL↦r]".

  have [pvlvl Hpvlvl] : is_Some (pvl1 !! lvl) by rewrite lookup_lt_is_Some; lia.
  have [svlvl Hsvlvl] : is_Some (svl1 !! lvl) by rewrite lookup_lt_is_Some; lia.
  rewrite (drop_S pvl1 pvlvl lvl); [|done]. rewrite (drop_S svl1 svlvl lvl); [|done].
  rewrite !own_loc_na_vec_cons.
  iDestruct "PL↦r" as "[PL↦ PL↦r]". iDestruct "SL↦r" as "[SL↦ SL↦r]".

  rewrite (_: Z.to_nat (Z.of_nat lvl) = lvl); [|lia]. wp_write. wp_pures.
  rewrite (_: Z.to_nat (Z.of_nat lvl) = lvl); [|lia].

  (** Inv access to get some resources from invariant
      before going to the next level in case lvl ≠ 0 *)
  wp_bind (_ <- _)%E.
  iInv "SInv" as ">H" "Hclose".
  iDestruct "H" as (γkn5 γr5 γp5 γgn5 lb5 ub5 ML5 kN5) "(%nodes5 & %LP5 & %LPN5 & %NG5 & Hγg' & Hγr5 & Hγkn5 & Hγp5 & Hγgn5 &
    HkN5 & Hnodes5 & HLP5 & HLnode5 & #TNG5 & (%VALdom5 & %VALLP5 & %SubLPN5NG5 & %LPl5 & %LTlb5ub5))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn5 γr5 γp5 γgn5 lb5 ub5 ML5. clear EQgname. iClear "Hγg'".

  destruct LtLENGlvlpn2lvl as [[[γl5 γsl5] γw5] HGlvlpn2lvl].
  iDestruct (ReachableInv_NodeTracked' with "Hγr5 Tpn2") as %γlpn2nodes5.
  iDestruct (big_sepS_elem_of_acc with "Hnodes5") as "[H Hnodes5]"; [exact γlpn2nodes5|].
  iDestruct "H" as (??????) "(T & HM & Pures & Res & NMI & BIG)".
  iDestruct (NodeTracked'_agree_1 with "Tpn2 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMpn2 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".
  iAssert (⌜ Glvlpn2.*1.*1 !! 0 = Some γlpn2 ⌝)%I with "[-]" as %Hγlpn2.
  { iDestruct "Pures" as "[Pure _]". iFrame "Pure". }

  iDestruct (NodeResource_dup with "Res") as "[Res Res']".
  iDestruct ("Hnodes5" with "[Pures Res BIG NMI]") as "Hnodes5".
  { repeat iExists _. iFrame "Tpn2 HMpn2 Pures Res BIG NMI". }

  iDestruct (ReachableInv_NodeTracked' with "Hγr5 Tcn2") as %γlcn2nodes5.
  iDestruct (big_sepS_elem_of_acc with "Hnodes5") as "[H Hnodes5]"; [exact γlcn2nodes5|].
  iDestruct "H" as (??????) "(T & HM & Pures & Res & NMI & BIG)".
  iDestruct (NodeTracked'_agree_1 with "Tcn2 T") as %<-. iClear "T".
  iDestruct (meta_agree with "HMcn2 HM") as %EQmeta. inversion EQmeta.
  subst genk keyv0 Vk Glvl nxt. clear EQmeta. iClear "HM".

  iDestruct (NodeResource_dup with "Res") as "[Res Res'']".
  iDestruct ("Hnodes5" with "[Pures Res BIG NMI]") as "Hnodes5".
  { repeat iExists _. iFrame "Tcn2 HMcn2 Pures Res BIG NMI". }
  wp_write.

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγr5 Hγkn5 Hγp5 Hγgn5 HkN5 HLP5 HLnode5 Hnodes5]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  iModIntro. wp_seq. wp_op.

  set pvl4 := take lvl pvl1 ++ #pn2 :: drop (S lvl) pvl1.
  set svl4 := take lvl svl1 ++ #cn2 :: drop (S lvl) svl1.
  iAssert (PL ↦∗ pvl4 ∗ SL ↦∗ svl4)%I with "[PL↦l PL↦ PL↦r SL↦l SL↦ SL↦r]" as "[PL↦ SL↦]".
  { iClear "#". iCombine "PL↦ PL↦r" as "PL↦r". iCombine "SL↦ SL↦r" as "SL↦r".
    rewrite -!own_loc_na_vec_cons.
    rewrite {3}(_: lvl = length (take lvl pvl1)); [|by rewrite take_length;lia].
    rewrite {5}(_: lvl = length (take lvl svl1)); [|by rewrite take_length;lia].
    iCombine "PL↦l PL↦r" as "PL↦". iCombine "SL↦l SL↦r" as "SL↦".
    rewrite -!own_loc_na_vec_app. iFrame. }

  destruct (decide (lvl = 0)) as [->|NEQlvl0]; last first.
  { (* Go to the next level *)
    (* Prepare loop invariant *)
    iAssert (FindLoopInv1 γr γgn keyv γkeyv l PL SL lc M (lvl - 1) ML V0')%I
      with "[lc↦ lc₁↦ lc₂↦ PL↦ SL↦ Res' Res'']" as "LInv'".
    { iDestruct "Res'" as "(_ & _ & #⊒pn2 & _)". iDestruct "Res''" as "(_ & _ & #⊒cn2 & _)".
      repeat iExists _. iFrame. iFrame "⊒V4". iSplitL; last iSplitL; last iSplitL; last iSplitL; last iSplitL.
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
          * iApply (view_at_mono with "⊒pn2"); [solve_lat|]. iIntros "⊒pn2".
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
          * iApply (view_at_mono with "⊒cn2"); [solve_lat|]. iIntros "⊒cn2".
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
    iApply ("IH2" $! (lvl - 1) with "[] HΦ †lc LInv'"). iPureIntro. lia. }

  (* Finished traversal on the bottom level *)
  iDestruct "Res'" as "(_ & _ & #⊒Mpn2@Vkpn2 & _)".
  iDestruct "Res''" as "(_ & _ & #⊒Mcn2@Vkcn2 & _)".
  iClear "IH2".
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

  iDestruct "LInv" as (p) "LInv".
  iMod (get_traversal_postcondition _ Vl4 V4 Vkcn2 Vkpn2 with "LInv HMpn2 Tpn2 HMcn2 Tcn2 ⊒M el4✓eVl4 M⊢Ml4 UBl4 [] Hγg
    SInv keyv↪γ Iγh Tγh []") as "H".
  5-6: lia. 1-4,8: done. 1-3: solve_lat.
  { iDestruct (mono_list_idx_own_get with "Hγw4◯") as "IDX"; [exact Eqgenl4|].
    iExists _. iFrame "IDX". } { iExists _. iFrame "HMl". }

  iDestruct "H" as "[getUB H]".
  iDestruct "H" as (????????) "(%gen & #GNγkeyv & #GL◯ & #links◯ & #OPli & #InESet & #⊒liop@V4 &
    (%LeVkV4 & %GLgen & %linksidx & %EQgen))".
  iModIntro. iApply ("HΦ" $! _ V4 pvl4 svl4 gen lidx γkg γgl GL links op li Vk).

  iSimpl in "⊒liop@V4".
  iDestruct (view_at_mono_2 _ V4 with "SeenKey@V0'") as "SeenKey@V4".
  { clear -LeV0'V1 LeV1Vl2V2 LeV2V2' LeV2'Vl4V4. solve_lat. }
  iFrame "PL↦ SL↦ GNγkeyv GL◯ links◯ OPli InESet ⊒liop@V4 ⊒V4 SeenKey@V4".

  iSplitL "getUB".
  { destruct (decide (keyvcn2 = keyv)) as [->|NEQkeyvcn2keyv].
    - iEval (rewrite bool_decide_true; [|lia]). subst gen.
      iIntros (n' γl') "(T & %Hn' & CM)".
      rewrite lookup_app_r in Hn'; [|by rewrite take_length; lia].
      rewrite take_length Nat.min_l in Hn'; [|lia]. inversion Hn'. subst n'. clear Hn'.
      iDestruct (NodeTracked'_agree_2 with "Tcn2 T") as %<-. iClear "T".
      iEval (rewrite bool_decide_true; [|lia]) in "getUB".
      iMod ("getUB" with "CM") as "H".
      iModIntro. iFrame "H".
    - iEval (rewrite bool_decide_false; [|lia]). done. }

  iSplitL; last iSplitL.
  - simpl. iSplitL.
    + repeat iExists _. iSplitL; last iSplitL; last iSplitL.
      2: { repeat iExists _. iFrame "HMpn2". }
      2: { iExists _. iFrame "Tpn2". }
      * iPureIntro. split_and!; try done.
        -- rewrite !list_lookup_fmap HGlvlpn2lvl. done.
        -- clear -LeVkpn2V2' LeV2'Vl4V4. solve_lat.
      * iApply (view_at_mono with "⊒Mpn2@Vkpn2"); [clear -LeVkpn2V2' LeV2'Vl4V4; solve_lat|].
        iIntros "⊒Mpn2".
        iDestruct (big_sepL_lookup _ _ 0 with "⊒Mpn2") as "H"; [done|]. iFrame "H".
    + iApply big_sepL_forall. iIntros (i x Hx).
      rewrite lookup_drop in Hx. apply lookup_lt_Some in Hx as LTSi.
      iDestruct (big_sepL_lookup _ _ (ML - i - 1) with "BIGpvl1") as "H".
      { rewrite lookup_take_Some. rewrite reverse_lookup_Some LENpvl1.
        rewrite (_: ML + 1 - S (ML - i - 1) = 1 + i); [|lia].
        split; [|lia]. split; [|lia]. done. }
      iDestruct "H" as (?????) "((-> & %LT & %Hγl' & %LeVk'V1) & HM & T & Seen)".
      have LeV1V4 : V1 ⊑ V4 by clear -LeV1Vl2V2 LeV2V2' LeV2'Vl4V4; solve_lat.
      repeat iExists _. iFrame "HM T Seen". iPureIntro. split_and!; try done; [|solve_lat].
      rewrite (_: ML - (ML - i - 1) = S i) in Hγl'; [|lia]. done.
  - simpl. iSplitL.
    + repeat iExists _. iSplitL; last iSplitL; last iSplitL.
      2: { repeat iExists _. iFrame "HMcn2". }
      2: { iExists _. iFrame "Tcn2". }
      * iPureIntro. split_and!; try done.
        -- rewrite !list_lookup_fmap HGlvlcn2lvl. done.
        -- clear -LeVkcn2V2' LeV2'Vl4V4. solve_lat.
        -- destruct (decide (keyvcn2 = keyv)) as [->|NEQkeyvcn2keyv].
           ++ rewrite bool_decide_true; [|lia]. done.
           ++ rewrite bool_decide_false; [|lia]. lia.
      * iApply (view_at_mono with "⊒Mcn2@Vkcn2"); [clear -LeVkcn2V2' LeV2'Vl4V4; solve_lat|].
        iIntros "⊒Mcn2".
        iDestruct (big_sepL_lookup _ _ 0 with "⊒Mcn2") as "H"; [done|]. iFrame "H".
    + iApply big_sepL_forall. iIntros (i x Hx).
      rewrite lookup_drop in Hx. apply lookup_lt_Some in Hx as LTSi.
      iDestruct (big_sepL_lookup _ _ (ML - i - 1) with "BIGsvl1") as "H".
      { rewrite lookup_take_Some. rewrite reverse_lookup_Some LENsvl1.
        rewrite (_: ML + 1 - S (ML - i - 1) = 1 + i); [|lia].
        split; [|lia]. split; [|lia]. done. }
      iDestruct "H" as (?????) "((-> & %LT & %Hγl' & %LeVk'V1) & HM & T & Seen)".
      have LeV1V4 : V1 ⊑ V4 by clear -LeV1Vl2V2 LeV2V2' LeV2'Vl4V4; solve_lat.
      iDestruct "HM" as (?) "HM".
      repeat iExists _. iFrame "HM T Seen". iPureIntro. split_and!; try done; [|solve_lat].
      rewrite (_: ML - (ML - i - 1) = S i) in Hγl'; [|lia]. done.
  - iPureIntro. split_and!; try done.
    + rewrite cons_length drop_length LENpvl1. lia.
    + rewrite cons_length drop_length LENsvl1. lia.
    + have LeV0V4 : V0 ⊑ V4 by clear -LeV0V0' LeV0'V1 LeV1Vl2V2 LeV2V2' LeV2'Vl4V4; solve_lat.
      solve_lat.
Qed.

End proof_queue_find.
