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

Section proof_queue_delete_upper_level.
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

Lemma queue_delete_upper_level_spec : queue_delete_upper_level_spec'.
Proof.
  intros N DISJ tid γg γkn γr γp γgn γl l n lb ub ML V genk keyv Vk1 Glvl nxt LTkeyvub NEQnl.
  iIntros "#⊒V #Hγg #SInv #Tn #HMn". iIntros (Φ) "!> Res HΦ".

  destruct (decide (Glvl = [])) as [->|NGlvl].
  { wp_pures. iApply ("HΦ" $! V). iFrame "⊒V". done. }
  have NZGlvl : length Glvl ≠ 0 by destruct Glvl.

  (* Prepare loop invariant *)
  have [clvl Hclvl] : ∃ clvl, clvl = length Glvl - 1 by eexists. rewrite -Hclvl.
  iAssert (∃ V', ⊒V' ∧ ⌜ V ⊑ V' ⌝)%I with "[]" as (V') "[#⊒V' %LeVV']". { iExists V. iFrame "⊒V". done. }
  iAssert ([∗ list] glvl ∈ reverse (drop (clvl + 1) Glvl),
    ∃ el eVl oloc esl,
      ⎡mono_list_lb_own glvl.2 esl⎤ ∗ ⌜ last esl = Some el ⌝ ∗
      OmoEinfo glvl.1.1 el eVl ∗ ⌜ (loc_event_msg eVl.(type)).1 = #(oloc &ₜ 1%Z) ⌝ ∗
      @{V'} OmoSeenEvent glvl.1.1 el)%I with "[]" as "#LInv".
  { rewrite drop_ge; [|lia]. done. }
  have LTclvl : clvl < length Glvl by lia.

  iDestruct "Res" as "(_ & _ & #⊒nxt & (%q & _ & n₁↦ & _))".
  clear Hclvl. iLöb as "IH" forall (clvl V' LTclvl LeVV') "LInv ⊒V'".
  wp_pures. destruct (decide (clvl = 0)) as [->|NEQclvl].
  - (* `clvl = 0`: We finished the final iteration. Now terminate *)
    simpl. wp_pures. iApply ("HΦ" $! V'). iFrame "⊒V'". iSplit; [done|].
    iApply big_sepL_forall. iIntros (i glvl Hi).
    have Hi' : reverse (drop 1 Glvl) !! (length (drop 1 Glvl) - i - 1) = Some glvl.
    { rewrite reverse_lookup_Some. apply lookup_lt_Some in Hi as LT. split; [|lia].
      rewrite (_: length (drop 1 Glvl) - S (length (drop 1 Glvl) - i - 1) = i); [done|]. lia. }
    iDestruct (big_sepL_lookup with "LInv") as "H"; [exact Hi'|]. iFrame "H".
  - (* `clvl ≠ 0`: We are at non-bottom layer. Try logical deletion *)
    rewrite bool_decide_false; [|lia].
    wp_pures. rewrite -[Z.to_nat 1]/(1%nat).
    wp_read. wp_pures. rewrite (_: Z.to_nat (Z.of_nat clvl) = clvl); [|lia]. wp_bind (!ʳˡˣ _)%E.

    (* Inv access *)
    iInv "SInv" as ">H" "Hclose".
    iDestruct "H" as (γkn1 γr1 γp1 γgn1 lb1 ub1 ML1 kN1) "(%nodes1 & %LP1 & %LPN1 & %NG1 & Hγg' & Hγr1 & Hγkn1 & Hγp1 & Hγgn1 &
      HkN1 & Hnodes1 & HLP1 & HLnode1 & #TNG1 & (%VALdom1 & %VALLP1 & %SubLPN1NG1 & %LPl1 & %LTlb1ub1))".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn1 γr1 γp1 γgn1 lb1 ub1 ML1. clear EQgname. iClear "Hγg'".

    iDestruct (ReachableInv_NodeTracked' with "Hγr1 Tn") as %γlnodes1.
    iDestruct (big_sepS_elem_of_acc with "Hnodes1") as "[H Hnodes1]"; [exact γlnodes1|].
    iDestruct "H" as (??????) "(#T & #HM & Pures & Res & NMI & BIG)".
    iDestruct (NodeTracked'_agree_1 with "Tn T") as %<-. iClear "T".
    iDestruct (meta_agree with "HMn HM") as %EQmeta. inversion EQmeta.
    subst genk0 keyv0 Vk Glvl0 nxt0. clear EQmeta. iClear "HM".

    have [glvl Hglvl] : is_Some (Glvl !! clvl) by rewrite lookup_lt_is_Some.
    iDestruct (big_sepL_lookup_acc with "BIG") as "[H BIG]"; [exact Hglvl|].
    iDestruct "H" as (????) "(Ml● & omol↦ & Hγw● & #Linkl & Hclvl)".
    iDestruct (mono_list_lb_own_get with "Hγw●") as "#Hγw◯".
    rewrite decide_True; [|lia].

    iDestruct (big_sepL_lookup with "⊒nxt") as "⊒clvl"; [exact Hglvl|].
    wp_apply (append_only_loc_relaxed_read with "[$Ml● $⊒clvl $omol↦ $⊒V']"); [solve_ndisj|].
    iIntros (el1 genl1 vl1 Vl1 V1 eVl1 eVln1)
      "(Pures' & Ml● & _ & #UBl1 & #el1✓eVl1 & _ & #el1=eln1 & #⊒V1 & _ & #⊒clvl'@V1 & omol↦)".
    iDestruct "Pures'" as %(Eqgenl1 & eVl1EV & LeV'V1 & eVln1EV & eVln1SYNC).

    iDestruct (big_sepL_lookup with "Linkl") as "H"; [exact Eqgenl1|].
    iDestruct "H" as (???????) "(el1✓eVl1' & [%eVl1EV' %CASEtval] & _)". clear keyv' Vk' Glvl'.
    iDestruct (OmoEinfo_agree with "el1✓eVl1 el1✓eVl1'") as %<-. iClear "el1✓eVl1'".
    rewrite eVl1EV in eVl1EV'. inversion eVl1EV'. subst vl1 Vl1.

    (* Close the invariant *)
    iDestruct ("BIG" with "[Ml● omol↦ Hγw● Hclvl]") as "BIG".
    { repeat iExists _. iFrame "Ml● omol↦". rewrite omo_insert_r_write_op.
      iFrame "Hγw● Hclvl". rewrite decide_True; [|lia]. iFrame "Linkl". }
    iDestruct ("Hnodes1" with "[Pures Res NMI BIG]") as "Hnodes1".
    { repeat iExists _. iFrame "Tn HMn Pures Res NMI BIG". }
    iMod ("Hclose" with "[Hγr1 Hγkn1 Hγp1 Hγgn1 HkN1 HLP1 HLnode1 Hnodes1]") as "_".
    { repeat iExists _. iFrame "∗#%". done. }

    iModIntro. wp_pures. destruct CASEtval as [-> | [-> _]]; last first.
    { (* We got a tagged link. We don't need to perform CAS. *)
      rewrite bool_decide_false; [|lia]. wp_op. rewrite (_: (Z.of_nat clvl - 1 = Z.of_nat (clvl - 1))%Z); [|lia].
      iApply ("IH" $! (clvl - 1) V1 with "[] [] n₁↦ HΦ [] ⊒V1").
      { iPureIntro. lia. } { solve_lat. }
      iModIntro. rewrite Nat.sub_add; [|lia]. iClear "IH".
      rewrite (drop_S Glvl glvl clvl); [|done]. rewrite reverse_cons.
      iApply big_sepL_snoc. iSplit.
      - rewrite (_: S clvl = clvl + 1); [|lia]. iApply (big_sepL_impl with "LInv").
        iModIntro. iIntros (i x Hi) "H". iDestruct "H" as (????) "(H1 & H2 & H3 & H4 & H5)".
        repeat iExists _. iFrame.
      - iDestruct (mono_list_lb_own_le (take (S genl1) (omo_write_op omol)) with "Hγw◯") as "Hγw◯'".
        { by apply prefix_take. }

        repeat iExists _. iFrame "Hγw◯' el1✓eVl1". rewrite eVl1EV. iSplit; last iSplit; [|done|].
        + iPureIntro. erewrite take_S_r; [|done]. rewrite last_snoc. done.
        + iExists (length El). iFrame "el1=eln1".
          iApply (OmoEview_mono_obj with "⊒clvl'@V1"); set_solver-. }

    (* We got untagged link. Now perform CAS *)
    simpl. wp_pures. rewrite (_: Z.to_nat (Z.of_nat clvl) = clvl); [|lia]. wp_bind (casʳˡˣ(_,_,_))%E.

    (* Inv access *)
    iInv "SInv" as ">H" "Hclose".
    iDestruct "H" as (γkn2 γr2 γp2 γgn2 lb2 ub2 ML2 kN2) "(%nodes2 & %LP2 & %LPN2 & %NG2 & Hγg' & Hγr2 & Hγkn2 & Hγp2 & Hγgn2 &
      HkN2 & Hnodes2 & HLP2 & HLnode2 & #TNG2 & (%VALdom2 & %VALLP2 & %SubLPN2NG2 & %LPl2 & %LTlb2ub2))".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn2 γr2 γp2 γgn2 lb2 ub2 ML2. clear EQgname. iClear "Hγg'".

    iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tn") as %γlnodes2.
    iDestruct (big_sepS_elem_of_acc with "Hnodes2") as "[H Hnodes2]"; [exact γlnodes2|].
    iDestruct "H" as (??????) "(#T & #HM & Pures & Res & NMI & BIG)".
    iDestruct (NodeTracked'_agree_1 with "Tn T") as %<-. iClear "T".
    iDestruct (meta_agree with "HMn HM") as %EQmeta. inversion EQmeta.
    subst genk0 keyv0 Vk Glvl0 nxt0. clear EQmeta. iClear "HM".

    iDestruct (big_sepL_lookup_acc with "BIG") as "[H BIG]"; [exact Hglvl|].
    iDestruct "H" as (El2 omol2 mol2 Vb2) "(Ml● & omol↦ & Hγw● & #Linkl' & Hclvl)".
    rewrite decide_True; [|lia].

    iMod (rel_objectively_intro (⊒∅) tid with "[]") as "#⊒∅".
    { iApply objective_objectively. iApply monPred_in_bot. }

    wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅ with "[$Ml● $omol↦ $⊒clvl $⊒V1]"); try done; [solve_ndisj|].
    iIntros (b2 el2 genl2 vl2 Vl2 V2 mol2' omol2' eVl2 eVln2)
      "(Pures' & _ & #el2✓eVl2 & #eln2✓eVln2 & Ml● & #⊒V2 & #⊒clvl'@V2 & omol↦ & CASE)".
    iDestruct "Pures'" as %(Eqgenl2 & eVl2EV & LeV1V2).

    (* Close the invariant *)
    iAssert (|==> NodesInv γkn γr γp γgn nodes2 lb ub l ML)%I
      with "[Ml● omol↦ CASE Hclvl Hγw● BIG Hnodes2 Res Pures NMI]" as ">Hnodes2".
    { iDestruct "CASE" as "[(Pures' & _) | [Pures' Vw2]]".
      - (* CAS failed *)
        iDestruct "Pures'" as %(-> & NEqvl2 & -> & Homol2 & eVln2EV & eVln2SYNC).
        iDestruct ("BIG" with "[Ml● omol↦ Hclvl Hγw●]") as "BIG".
        { repeat iExists _. iFrame "Ml● omol↦". rewrite Homol2 omo_insert_r_write_op decide_True; [|lia].
          iFrame "Hγw● Hclvl Linkl'". }
        iModIntro. iApply "Hnodes2".
        repeat iExists _. iFrame "Tn HMn Res BIG NMI Pures".
      - (* CAS success *)
        iDestruct "Pures'" as %(-> & -> & ->).
        iDestruct "Vw2" as (Vw2 (Eqmol2 & Homol2 & eVln2EV & eVln2SYNC & LeVl2Vw2 & NEqVl2Vw2 & NLeV2Vl2 & NEqV1V2 & _)) "_".

        iDestruct (big_sepL_lookup with "Linkl'") as "H"; [exact Eqgenl2|].
        iDestruct "H" as (???????) "(el2✓eVl2' & [%eVl2EV' _] & _ & _ & HM & T & (%H1 & %H2 & %H3) & _)".
        iDestruct (OmoEinfo_agree with "el2✓eVl2 el2✓eVl2'") as %<-. iClear "el2✓eVl2'".
        rewrite eVl2EV in eVl2EV'. inversion eVl2EV'. subst node'0 tval Vm0. clear eVl2EV'.

        destruct clvl; [done|]. iCombine "Hγw● Hclvl" as "Hγw●".
        iMod (mono_list_auth_own_update (omo_write_op omol2') with "Hγw●") as "[[Hγw● Hγw●'] _]".
        { rewrite Homol2 omo_append_w_write_op. by apply prefix_app_r. }

        iDestruct (OmoSnapOmo_get with "Ml●") as "#Ml◯".
        iDestruct ("BIG" with "[Ml● omol↦ Hγw● Hγw●']") as "BIG".
        { repeat iExists _. iFrame "Ml● omol↦ Hγw● Hγw●'".
          rewrite Homol2 omo_append_w_write_op decide_True; [|lia].
          iApply big_sepL_snoc. iFrame "Linkl'".
          repeat iExists _. iFrame "eln2✓eVln2 HM T". rewrite eVln2EV. iSplit; last iSplit.
          - iPureIntro. split; [done|]. by right.
          - apply lookup_lt_Some in Eqgenl2 as LT. rewrite -omo_write_op_length in LT.
            rewrite -omo_write_op_length {1}(_: length omol2 = S (length omol2 - 1)); [|lia].
            repeat iExists _. iFrame "Ml◯ el2✓eVl2". iPureIntro. rewrite eVl2EV. split; [|done].
            rewrite omo_append_w_write_op lookup_app_l; [done|].
            rewrite -omo_write_op_length. lia.
          - iPureIntro. split_and!; try done. solve_lat. }

        iModIntro. iApply "Hnodes2".
        repeat iExists _. iFrame "Tn HMn Res Pures NMI BIG". }

    iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 Hγgn2 HkN2 HLP2 HLnode2 Hnodes2]") as "_".
    { repeat iExists _. iFrame "∗#%". done. }

    (* Now retry again on this level *)
    iModIntro. wp_seq. by iApply ("IH" $! clvl V' with "[] [] n₁↦ HΦ LInv ⊒V'").
Qed.

End proof_queue_delete_upper_level.
