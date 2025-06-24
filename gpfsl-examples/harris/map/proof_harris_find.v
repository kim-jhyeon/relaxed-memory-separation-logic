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

Section Harris_find.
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

Definition HLoopInv γr γgn γk γko γh p M eh l lic lb keyv : vProp :=
  ∃ np nf np' pidx,
    HLoopInvInternal p pidx γr γgn γk γko γh M eh l lb keyv np nf np' ∗
    lic ↦ #np ∗ (lic >> 1) ↦ #nf ∗ (lic >> 2) ↦ #np'.

Lemma harris_find_spec :
  harris_find_spec_strong' harris_find.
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

  iIntros (Φ) "!> (lc↦ & lc₁↦ & LInv) HΦ". iLöb as "IH1". (* Outer Löb induction *)

  wp_lam. wp_apply wp_new; [done|lia|done|].
  iIntros (lic) "([†lic|%] & lic↦ & _)"; [|lia]. wp_pures.
  rewrite !own_loc_na_vec_cons !shift_0 !shift_lblock_assoc /=.
  iDestruct "lic↦" as "(lic↦ & lic₁↦ & lic₂↦ & lic₃↦ & _)".
  wp_read. wp_write. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_write.
  wp_pures. rewrite -[Z.to_nat 2]/(2%nat) -[Z.to_nat 1]/(1%nat). wp_read. wp_write.

  iAssert (∃ γnl, NodeTracked' γr γgn γnl nl ∗ LinkPointsTo γr (Link γh eh) γnl)%I with "[-]" as "#eh↦ₗγnl".
  { iDestruct "LInv" as (????????) "(PATH✓ & %Hp & #lip✓eVlp & #lif✓eVlf & #Tnp & (%γnf & #Tnf & #lif↦ₗγnf) &
      (%Lnpidx & %Ltzpkeyv & %Hpidx & %eVlpEV & %LASTp & %eVlfEV) & [%Ln0 %EQLn] & #Ln✓ & %INCLLn & #HMLn & #LDLn)".
    inversion LASTp. subst lif. iExists _. iFrame "Tnf lif↦ₗγnf". }

  iAssert (∃ p, HLoopInv γr γgn γk γko γh p M eh l lic lb keyv)%I with "[LInv lic↦ lic₁↦ lic₂↦]" as (p) "LInv".
  { iExists _. repeat iExists _. iFrame "LInv lic↦ lic₁↦ lic₂↦". }

  wp_bind (harris_find_inner _)%E.
  iCombine "LInv ⊒Mh0 ⊒Vkl ⊒M" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0") as (V0')
    "(#⊒V0' & %LeV0V0' & (LInv@V0' & #⊒Mh0@V0' & #⊒Vkl@V0' & #⊒M@V0'))".
  iDestruct (view_at_unfold with "⊒Vkl@V0'") as "⊒Vkl@V0''".
  rewrite monPred_at_in. iDestruct "⊒Vkl@V0''" as %LeVklV0'. iClear "⊒Vkl@V0'".
  iLöb as "IH2" forall (p V0' LeV0V0' LeVklV0') "⊒V0' ⊒Mh0@V0' ⊒M@V0'". (* Inner Löb induction *)
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat).
  iDestruct "LInv@V0'" as (????) "(H & lic↦ & lic₁↦ & lic₂↦)".
  iDestruct "H" as (????????) "(PATH✓ & %Hp & #lip✓eVlp & #lif✓eVlf & #Tnp & (%γnf & #Tnf & #lif↦ₗγnf) &
    (%Lnpidx & %Ltzpkeyv & %Hpidx & %eVlpEV & %LASTp & %eVlfEV) & [%Ln0 %EQLn] & #Ln✓ & %INCLLn & #HMLn & #LDLn)".
  apply lookup_lt_Some in Hpidx as LTpidx.
  rewrite !view_at_objective_iff. iDestruct (view_at_elim with "⊒V0' lic₁↦") as "lic₁↦".
  wp_read. wp_pures. rewrite shift_0. wp_bind (!ᵃᶜ_)%E.

  (* Inv access 1 *)
  iInv "HInv" as ">H" "Hclose".
  iDestruct "H" as (γkn1 γr1 γp1 γgn1 lb1 ub1 kN1 nodes1 LP1 LPN1) "(%NG1 & Hγg' & Hγr1 &
    Hγkn1 & Hγp1 & Hγgn1 & HkN1 & Hnodes1 & HLP1 & HLnode1 & #TNG1 & (%VALdom1 & %VALLP1 &
    %SubLPN1NG1 & %LPl1 & %LTlb1ub1))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn1 γr1 γp1 γgn1 lb1 ub1. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr1 Tnf") as %INnfnodes1.
  iDestruct (big_sepS_delete with "Hnodes1") as "[H Hnodes1]"; [exact INnfnodes1|].
  iDestruct "H" as (nf' γls1 El1 omol1 mol1 keyv1 dval1 Vb1 Vk1 genk1 γw1)
    "(Ml1● & omol1↦ & #HMl1 & #HMl1₁ & %COND_dval1 & Hγw1 & #Tγl1 & RESl1 & Linkl1 & LastLinkl1)".
  iDestruct (NodeTracked'_agree_1 with "Tnf Tγl1") as %<-. iClear "Tγl1".

  iAssert (SeenEdges γnf {[0]} ∗ ⌜ Vk1 ⊑ V0' ∧ (∃ zf, last Ln.*2 = Some zf ∧ (zf < keyv1)%Z) ⌝)%I
    with "[-]" as "[#⊒Mnf0 [%LeVk1V0' %LTLASTLnkeyv1]]".
  { rewrite last_lookup' in LASTp.
    have [[n nz] Hlz] : is_Some (Ln !! (length p - 1)).
    { rewrite EQLn -last_lookup' last_is_Some. unfold not. intros. subst Ln. by destruct p. }
    iDestruct "PATH✓" as "(_ & _ & BIG)". iClear "LDLn".
    rewrite big_sepL2_lookup; [|done|done].
    iDestruct "BIG" as (?) "(#Wmsg & #lif✓eVlf' & _ & #⊒eVl@V0')". rewrite !view_at_objective_iff.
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

    iDestruct (view_at_unfold with "⊒eVl@V0'") as "⊒eVl@V0''".
    rewrite monPred_at_in. iDestruct "⊒eVl@V0''" as %LeVmV0'. rewrite EV /= in LeVmV0'.
    iDestruct (view_at_mono_2 _ V0' with "RESl1") as "RESl1"; [solve_lat|].
    iDestruct (view_at_elim with "⊒V0' RESl1") as "(_ & #Seen & _)".
    iFrame "Seen". iPureIntro. split; [solve_lat|].
    exists nz. split; [|done]. rewrite fmap_last last_lookup' -EQLn Hlz. done. }

  (* Apply `traverse_step_pre` on the head location before acquire read *)
  have keyvkN1 : keyv ∈ dom kN1 by apply VALdom1.
  rewrite elem_of_dom in keyvkN1. destruct keyvkN1 as [x kN1keyv].
  iDestruct (big_sepM_lookup_acc with "HkN1") as "[H HkN1]"; [exact kN1keyv|].
  iDestruct "H" as (???? E1 omo1 ES1 GL1) "(-> & #keyv↪γ' & Mkeyv● & OEI1 & %COND_ES1 & H)".
  iDestruct (ghost_map_elem_agree with "keyv↪γ keyv↪γ'") as %EQ.
  inversion EQ. subst γk0 γks0 γko0 γkg0. clear EQ. iClear "keyv↪γ'".

  iDestruct (OmoAuth_OmoEview with "Mkeyv● ⊒M") as %VAL_M_E1.
  iDestruct (traverse_step_pre with "OEI1 ⊒M ⊒Mnf0") as (Mnf) "(%SubMnf0Mnf & #⊒Mnf & #M⊢Mnf)".
  { rewrite elem_of_subseteq. intros e eM.
    apply VAL_M_E1 in eM as E1e. rewrite -COND_ES1 in E1e. done. }
  iDestruct ("HkN1" with "[Mkeyv● OEI1 H]") as "HkN1".
  { repeat iExists _. iFrame "Mkeyv● keyv↪γ OEI1 H". iPureIntro. split_and!; try done. }

  iDestruct "⊒Mnf" as (iMnf) "[⊒iMnf COND_iMnf]".
  wp_apply (append_only_loc_acquire_read with "[$Ml1● $omol1↦ $⊒iMnf $⊒V0']"); [solve_ndisj|].
  iIntros (el1 genl1 vl1 Vl1 V1 eVl1 eVln1)
    "(Pures & Ml1● & _ & #UBl1 & #el1✓eVl1 & _ & #el1=eln1 & #⊒V1 & #⊒Mnf'@V1 & omol1↦)".
  iDestruct "Pures" as %(Eqgenl1 & eVl1EV & LeV0'Vl1V1 & eVln1EV & eVln1SYNC).

  iDestruct "Linkl1" as "#Linkl1".
  iDestruct (mono_list_lb_own_get with "Hγw1") as "#Hγw1◯".
  iDestruct (NodeResource_dup with "RESl1") as "[RESl1 RESl1']".
  iDestruct (big_sepS_delete_2 with "[Ml1● omol1↦ LastLinkl1 RESl1' Hγw1] Hnodes1") as "Hnodes1".
  { repeat iExists _. iFrame "Ml1● omol1↦". rewrite omo_insert_r_write_op.
    iFrame "LastLinkl1 Linkl1 RESl1' Hγw1 HMl1 HMl1₁ Tnf". done. }

  (** Case analysis:
      1. read value = #null                           : Try physical deletion & ready to commit `Lookup false`
      2. read value not null, untagged ∧ keyv ≤ keyv2 : Try physical deletion
        2-1. keyv = keyv2 : Ready to commit `Lookup true`
        2-2. keyv ≠ keyv2 : Ready to commit `Lookup false`
      3. read value not null, untagged ∧ keyv2 < keyv : Go to next iteration
      4. read value not null, tagged                  : Go to next iteration
  *)

  iAssert (∃ oloc tval, ⌜ vl1 = #(oloc &ₜ tval) ⌝ ∗
      (* Case 1, 2 *)
    ( (⌜ tval = 0%Z ∧ (keyv ≤ keyv1)%Z ⌝ ∗
        harris_find_post γr γgn γk γks γkg keyv np nf
          (if decide (keyv = keyv1 ∧ 0%Z = 0%Z)
          then Some dval1
          else None) M V1 true)
      (* Case 3, 4 *)
    ∨ (⌜ keyv1 ≠ ub ∧ ((tval = 0%Z ∧ (keyv1 < keyv)%Z) ∨ tval = 1%Z) ⌝)))%I with "[-]" as (??) "[-> #CASE]".
  { destruct (decide (keyv1 = ub)) as [->|NEQkeyv1ub].
    - (* Case 1 *)
      rewrite decide_False; [|lia].
      iDestruct "Linkl1" as (?) "[EINFO [%Hwr %EV]]".
      rewrite Hwr in Eqgenl1. destruct genl1; [|done]. inversion Eqgenl1. subst el1. clear Eqgenl1.
      iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
      rewrite eVl1EV /= in EV. inversion EV. subst vl1 Vl1. iExists None,0%Z. iSplit; [done|].
      iLeft. iSplit. { iPureIntro. split; [done|]. lia. }

      iApply (harris_find_post_get V0' _ 0 _ _ _ _ _ _ _ _ _ _ pidx with "[PATH✓] ⊒V1 ⊒M ⊒Mh0 [] keyv↪γ Hγr1 HkN1 Hnodes1 []
        Hγw1◯ Tnf el1✓eVl1 M⊢Mnf [] HMl1 HMl1₁ RESl1 [] HMl₁").
      { solve_lat. } { rewrite eVl1EV. done. } { solve_lat. } { rewrite decide_False; [|lia]. done. }
      { lia. } { lia. } { done. } { by rewrite Hwr. } { lia. }
      + iExists lip,lif,eVlp,eVlf,tvalp,tvalf. iExists Ln,zp. iFrame "PATH✓ lip✓eVlp lif✓eVlf Tnp Ln✓ HMLn LDLn".
        iSplit; [done|]. iSplit. { iExists _. iFrame "Tnf lif↦ₗγnf". done. } iPureIntro. split_and!; try done.
      + iExists iMnf. iSplitL.
        { iDestruct (OmoEview_nonempty with "⊒iMnf") as %H.
          iApply (OmoEview_mono_obj with "⊒Mnf'@V1"); try set_solver-. done. }

        iApply view_at_objective_iff. iApply big_sepS_singleton.
        iDestruct (big_sepS_elem_of _ _ 0 with "COND_iMnf") as "H"; [set_solver|].
        iFrame "H".
      + rewrite decide_False; [|lia]. iExists _. iFrame "el1✓eVl1". iPureIntro. rewrite eVl1EV. done.
      + iApply big_sepS_forall. iIntros (e eMnf).
        iDestruct (big_sepS_elem_of with "COND_iMnf") as "H"; [exact eMnf|].
        iDestruct "H" as (e') "[e=e' %e'iMnf]".
        iDestruct (big_sepS_elem_of with "UBl1") as "e'≤e0"; [exact e'iMnf|].
        iApply (OmoEq_Le_trans with "e=e' e'≤e0").
      + iExists {[length El1]}. iSplitL.
        * iApply (OmoEview_mono_obj with "⊒Mnf'@V1"); set_solver-.
        * iApply view_at_objective_iff. iApply big_sepS_singleton.
          iExists _. iFrame "el1=eln1". iPureIntro. set_solver-.
    - rewrite decide_True; [|lia].
      iDestruct (big_sepL_lookup with "Linkl1") as "H"; [exact Eqgenl1|].
      iDestruct "H" as (????????) "(#EINFO & _ & [%EV %CASEtval] & _)".
      iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
      rewrite eVl1EV in EV. inversion EV. subst vl1 Vl1. clear EV.
      iExists _,_. iSplit; [done|]. des; subst tval; last first.
      { (* Case 4 *) iRight. iPureIntro. split; [lia|]. by right. }

      have [LTkeyv1keyv|LEkeyvkeyv1] : (keyv1 < keyv ∨ keyv ≤ keyv1)%Z by lia.
      { (* Case 3 *) iRight. iPureIntro. split; [lia|]. by left. }

      (* Case 2 *)
      iLeft. iSplit; [done|].
      iApply (harris_find_post_get V0' _ genl1 _ _ _ _ _ _ _ _ _ _ pidx with "[PATH✓] ⊒V1 ⊒M ⊒Mh0 [] keyv↪γ Hγr1 HkN1 Hnodes1 []
        Hγw1◯ Tnf el1✓eVl1 M⊢Mnf [] HMl1 HMl1₁ RESl1 [] HMl₁").
      { solve_lat. } { by rewrite eVl1EV. } { solve_lat. } { destruct (decide (keyv1 = keyv)); [solve_lat|done]. }
      { lia. } { lia. } { done. } { done. } { lia. }
      + iExists lip,lif,eVlp,eVlf,tvalp,tvalf. iExists Ln,zp. iFrame "PATH✓ lip✓eVlp lif✓eVlf Tnp Ln✓ HMLn LDLn".
        iSplit; [done|]. iSplit. { iExists _. iFrame "Tnf lif↦ₗγnf". done. } iPureIntro. split_and!; try done.
      + iExists iMnf. iSplitL.
        { iDestruct (OmoEview_nonempty with "⊒iMnf") as %H.
          iApply (OmoEview_mono_obj with "⊒Mnf'@V1"); try set_solver-. done. }

        iApply view_at_objective_iff. iApply big_sepS_singleton.
        iDestruct (big_sepS_elem_of _ _ 0 with "COND_iMnf") as "H"; [set_solver|].
        iFrame "H".
      + rewrite decide_True; [|lia]. iFrame "Linkl1".
      + iApply big_sepS_forall. iIntros (e eMnf).
        iDestruct (big_sepS_elem_of with "COND_iMnf") as "H"; [exact eMnf|].
        iDestruct "H" as (e') "[e=e' %e'iMnf]".
        iDestruct (big_sepS_elem_of with "UBl1") as "e'≤e0"; [exact e'iMnf|].
        iApply (OmoEq_Le_trans with "e=e' e'≤e0").
      + iExists {[length El1]}. iSplitL.
        * iApply (OmoEview_mono_obj with "⊒Mnf'@V1"); set_solver-.
        * iApply view_at_objective_iff. iApply big_sepS_singleton.
          iExists _. iFrame "el1=eln1". iPureIntro. set_solver-. }

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγr1 Hγkn1 Hγp1 HkN1 HLP1 HLnode1 Hnodes1 Hγgn1]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  iDestruct (view_at_elim with "⊒V0' lic↦") as "lic↦".
  iDestruct (view_at_elim with "⊒V0' lic₂↦") as "lic₂↦".

  iModIntro. wp_pures. destruct (decide (tval = 0%Z)) as [->|NEQtval0]; last first.
  { (* Read tagged pointer. Go into loop *)
    iDestruct (view_at_elim with "⊒V0' PATH✓") as "PATH✓".
    iDestruct "CASE" as "[[[-> _] _]|[%NEQkeyv1ub [[-> %LTkeyv1keyv]|->]]]"; [done..|].
    rewrite bool_decide_false; [|done]. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.

    set p' := p ++ [Link γnf el1].
    set Ln' := Ln ++ [(nf, keyv1)].
    iAssert (HLoopInv γr γgn γk γko γh p' M eh l lic lb keyv)%I with "[PATH✓ lic↦ lic₁↦ lic₂↦]" as "LInv".
    { rewrite decide_True; [|lia].
      iDestruct (big_sepL_lookup with "Linkl1") as "H"; [exact Eqgenl1|].
      iDestruct "H" as (????????) "(EINFO & ⊒el1@Vl1 & [%EV _] & _ & HMnode' & Tnode' & el1↦ₗγl' & _)".
      iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
      rewrite eVl1EV in EV. inversion EV. subst oloc tval Vm. clear EV.

      do 3 iExists _. iExists pidx. iFrame "lic↦ lic₁↦ lic₂↦".
      iExists lip,(Link γnf el1),eVlp,eVl1,tvalp,1%Z. iExists Ln',zp. iFrame "el1✓eVl1 Tnp lip✓eVlp". iSplitL "PATH✓ M⊢Mnf".
      { iDestruct "PATH✓" as "(H1 & H2 & H3)". iSplitL "H1"; last iSplitL "H2".
        - iApply (PathConsistency_snoc with "H1 []"); [done|]. iFrame "lif↦ₗγnf".
        - iApply big_sepL_snoc. iFrame "H2". iExists _. iFrame "M⊢Mnf". simpl.
          iApply big_sepS_forall. iIntros (e eMnf).
          iDestruct (big_sepS_elem_of with "COND_iMnf") as "H"; [exact eMnf|].
          iDestruct "H" as (e') "[e=e' %e'iMnf]".
          iDestruct (big_sepS_elem_of with "UBl1") as "e'≤e0"; [exact e'iMnf|].
          iApply (OmoEq_Le_trans with "e=e' e'≤e0").
        - iApply big_sepL2_snoc. iFrame "H3".
          repeat iExists _. iFrame "el1✓eVl1". rewrite eVl1EV /=. iSplit; last iSplit.
          + repeat iExists _. iFrame "Tnf HMl1 Hγw1◯". iPureIntro.
            rewrite elem_of_list_lookup. by eexists.
          + iDestruct (view_at_mono_2 _ V1 with "⊒el1@Vl1") as "⊒el1@V1"; [solve_lat|].
            iDestruct (view_at_elim with "⊒V1 ⊒el1@V1") as "⊒el1".
            iExists {[el1]}. iFrame "⊒el1". iApply big_sepS_singleton.
            iExists el1. iSplitL; [|iPureIntro; set_solver-].
            iApply (OmoEq_get_from_Einfo with "el1✓eVl1").
          + iApply monPred_in_mono; [|iFrame "⊒V1"]. simpl. solve_lat. }
      iSplit. { iPureIntro. rewrite lookup_app_l; [done|]. apply lookup_lt_Some in Hpidx. lia. }
      iSplit. { iExists _. iFrame "Tnode' el1↦ₗγl'". }
      iSplit; last iSplit; last iSplit; last iSplit; last iSplit.
      - iPureIntro. rewrite eVl1EV last_snoc. split_and!; try done;
        (rewrite lookup_app_l; [done|]); apply lookup_lt_Some in Hpidx; lia.
      - iPureIntro. rewrite !app_length /=. split; [|lia]. rewrite lookup_app_l; [done|]. apply lookup_lt_Some in Lnpidx. lia.
      - iIntros (?????). apply lookup_lt_Some in Lnpidx as LTpidxLn.
        des. destruct (decide (i = length Ln - 1)) as [->|NEQi].
        + rewrite Nat.sub_add in H1; [|lia]. rewrite lookup_app_1_eq in H1. inversion H1. subst lz'. clear H1.
          rewrite lookup_app_l in H; [|lia]. rewrite -EQLn -last_lookup' LASTp in H. inversion H. subst li. clear H.
          iExists _,_. iFrame "lif✓eVlf". rewrite eVlfEV. done.
        + apply lookup_lt_Some in H1 as LTi. rewrite app_length /= in LTi.
          rewrite !lookup_app_l in H,H0,H1; try lia.
          iApply ("Ln✓" $! i li lz lz'). iPureIntro. split_and!; try done.
      - iPureIntro. apply lookup_lt_Some in Lnpidx as LTpidxLn.
        intros. destruct (decide (i = length Ln - 1)) as [->|NEQi].
        + rewrite Nat.sub_add in H0; [|lia]. rewrite lookup_app_1_eq in H0. inversion H0. subst lz'. clear H0.
          rewrite lookup_app_l in H; [|lia].
          des. rewrite fmap_last last_lookup' H in LTLASTLnkeyv1. inversion LTLASTLnkeyv1. subst zf. done.
        + apply lookup_lt_Some in H0 as LTi. rewrite app_length /= in LTi.
          rewrite !lookup_app_l in H,H0; try lia. eapply INCLLn; try done.
      - iApply big_sepL_snoc. iFrame "HMLn". iExists _,_. iFrame "HMl1₁".
      - rewrite !drop_app_le. iApply big_sepL2_snoc. 2,3: lia.
        iFrame "LDLn". iExists _,_. iFrame "el1✓eVl1". rewrite eVl1EV. iSplit; [|done].
        repeat iExists _. iFrame "Tnf HMl1 Hγw1◯". iPureIntro. rewrite elem_of_list_lookup. by eexists. }

    iDestruct (view_at_intro_incl with "LInv ⊒V1") as (V1') "(#⊒V1' & %LeV1V1' & LInv@V1')".
    iDestruct (view_at_mono_2 _ V1' with "⊒Mh0@V0'") as "⊒Mh0@V1'"; [solve_lat|].
    iDestruct (view_at_mono_2 _ V1' with "⊒M@V0'") as "⊒M@V1'"; [solve_lat|].
    iApply ("IH2" $! p' V1' with "[] [] lc↦ lc₁↦ HΦ †lic lic₃↦ LInv@V1' ⊒V1' ⊒Mh0@V1' ⊒M@V1'");
    iPureIntro; solve_lat. }

  simpl. wp_pures. rewrite -[Z.to_nat 1]/(1%nat).
  iDestruct (view_at_mono_2 _ V1 with "RESl1") as "RESl1"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V1 RESl1") as "(_ & _ & [% nf₁↦] & _)". wp_read. wp_pures.
  have [LTkeyv1keyv|LEkeyvkeyv1] : (keyv1 < keyv ∨ keyv ≤ keyv1)%Z by lia.
  { (* Current node has smaller key than the key in question. Thus, go into next loop *)
    iDestruct (view_at_elim with "⊒V0' PATH✓") as "PATH✓".
    iDestruct "CASE" as "[[[_ %LE] _]|[%NEQkeyv1ub [_|%Contra]]]"; try lia.
    rewrite bool_decide_true; [|done].
    wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write. wp_pures. rewrite !shift_0. wp_write.
    wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_write.

    set p' := p ++ [Link γnf el1].
    set Ln' := Ln ++ [(nf, keyv1)].
    (* FIXME: this part has some level of repetition with previous proof *)
    iAssert (HLoopInv γr γgn γk γko γh p' M eh l lic lb keyv)%I with "[PATH✓ lic↦ lic₁↦ lic₂↦]" as "LInv".
    { rewrite decide_True; [|lia].
      iDestruct (big_sepL_lookup with "Linkl1") as "H"; [exact Eqgenl1|].
      iDestruct "H" as (????????) "(EINFO & ⊒el1@Vl1 & [%EV _] & _ & HMnode' & Tnode' & el1↦ₗγl' & _)".
      iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
      rewrite eVl1EV in EV. inversion EV. subst oloc tval Vm. clear EV.

      do 3 iExists _. iExists (length p). iFrame "lic↦ lic₁↦ lic₂↦".
      iExists (Link γnf el1),(Link γnf el1),eVl1,eVl1,0%Z,0%Z. iExists Ln',keyv1.
      iFrame "el1✓eVl1". iSplitL "PATH✓".
      { iDestruct "PATH✓" as "(H1 & H2 & H3)". iSplitL "H1"; last iSplitL "H2".
        - iApply (PathConsistency_snoc with "H1 []"); [done|]. iFrame "lif↦ₗγnf".
        - iApply big_sepL_snoc. iFrame "H2". iExists _. iFrame "M⊢Mnf". simpl.
          iApply big_sepS_forall. iIntros (e eMnf).
          iDestruct (big_sepS_elem_of with "COND_iMnf") as "H"; [exact eMnf|].
          iDestruct "H" as (e') "[e=e' %e'iMnf]".
          iDestruct (big_sepS_elem_of with "UBl1") as "e'≤e0"; [exact e'iMnf|].
          iApply (OmoEq_Le_trans with "e=e' e'≤e0").
        - iApply big_sepL2_snoc. iFrame "H3".
          repeat iExists _. iFrame "el1✓eVl1". rewrite eVl1EV /=. iSplit; last iSplit.
          + repeat iExists _. iFrame "Tnf HMl1 Hγw1◯". iPureIntro.
            rewrite elem_of_list_lookup. by eexists.
          + iDestruct (view_at_mono_2 _ V1 with "⊒el1@Vl1") as "⊒el1@V1"; [solve_lat|].
            iDestruct (view_at_elim with "⊒V1 ⊒el1@V1") as "⊒el1".
            iExists {[el1]}. iFrame "⊒el1". iApply big_sepS_singleton.
            iExists el1. iSplitL; [|iPureIntro; set_solver-].
            iApply (OmoEq_get_from_Einfo with "el1✓eVl1").
          + iApply monPred_in_mono; [|iFrame "⊒V1"]. simpl. solve_lat. }
      iSplit. { iPureIntro. rewrite lookup_app_l; [done|]. apply lookup_lt_Some in Hpidx. lia. }
      iSplit. { iFrame "Tnf". } iSplit. { iExists _. iFrame "Tnode' el1↦ₗγl'". }
      iSplit; last iSplit; last iSplit; last iSplit; last iSplit.
      - iPureIntro. rewrite lookup_app_1_eq EQLn lookup_app_1_eq eVl1EV last_snoc. split_and!; try done.
      - iPureIntro. rewrite !app_length /=. split; [|lia]. rewrite lookup_app_l; [done|]. apply lookup_lt_Some in Lnpidx. lia.
      - iIntros (?????). apply lookup_lt_Some in Lnpidx as LTpidxLn.
        des. destruct (decide (i = length Ln - 1)) as [->|NEQi].
        + rewrite Nat.sub_add in H1; [|lia]. rewrite lookup_app_1_eq in H1. inversion H1. subst lz'. clear H1.
          rewrite lookup_app_l in H; [|lia]. rewrite -EQLn -last_lookup' LASTp in H. inversion H. subst li. clear H.
          iExists _,_. iFrame "lif✓eVlf". rewrite eVlfEV. done.
        + apply lookup_lt_Some in H1 as LTi. rewrite app_length /= in LTi.
          rewrite !lookup_app_l in H,H0,H1; try lia.
          iApply ("Ln✓" $! i li lz lz'). iPureIntro. split_and!; try done.
      - iPureIntro. apply lookup_lt_Some in Lnpidx as LTpidxLn.
        intros. destruct (decide (i = length Ln - 1)) as [->|NEQi].
        + rewrite Nat.sub_add in H0; [|lia]. rewrite lookup_app_1_eq in H0. inversion H0. subst lz'. clear H0.
          rewrite lookup_app_l in H; [|lia].
          des. rewrite fmap_last last_lookup' H in LTLASTLnkeyv1. inversion LTLASTLnkeyv1. subst zf. done.
        + apply lookup_lt_Some in H0 as LTi. rewrite app_length /= in LTi.
          rewrite !lookup_app_l in H,H0; try lia. eapply INCLLn; try done.
      - iApply big_sepL_snoc. iFrame "HMLn". iExists _,_. iFrame "HMl1₁".
      - iClear "LDLn". do 2 (rewrite drop_ge; [|by rewrite app_length /=; lia]). by iApply big_sepL2_nil. }

    iDestruct (view_at_intro_incl with "LInv ⊒V1") as (V1') "(#⊒V1' & %LeV1V1' & LInv@V1')".
    iDestruct (view_at_mono_2 _ V1' with "⊒Mh0@V0'") as "⊒Mh0@V1'"; [solve_lat|].
    iDestruct (view_at_mono_2 _ V1' with "⊒M@V0'") as "⊒M@V1'"; [solve_lat|].
    iApply ("IH2" $! p' V1' with "[] [] lc↦ lc₁↦ HΦ †lic lic₃↦ LInv@V1' ⊒V1' ⊒Mh0@V1' ⊒M@V1'");
    iPureIntro; solve_lat. }

  (* Now we're done. Stop traversing *)
  rewrite (bool_decide_false (keyv1 < keyv)%Z); [|lia].
  wp_pures. rewrite -[Z.to_nat 3]/(3%nat). wp_write.
  wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_read.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_pures.

  destruct (decide (np' = nf)) as [->|NEQnp'nf].
  { (* Skip physical deletion *)
    rewrite (bool_decide_true (loc_to_tagged_loc nf = loc_to_tagged_loc nf)); [|done].
    wp_pures. wp_if.
    iDestruct "CASE" as "[[_ Post]|[_ [[_ %Contra]|%Contra]]]"; try lia.

    wp_pures. rewrite !shift_0. wp_read. wp_write.
    wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_write.
    wp_pures. rewrite -[Z.to_nat 3]/(3%nat). wp_read. wp_let.

    wp_apply (wp_delete _ _ _ _ [ #np; #nf; #nf; #(bool_decide (keyv1 = keyv))]%V
      with "[lic↦ lic₁↦ lic₂↦ lic₃↦ †lic]"); [solve_ndisj|simpl;lia|..].
    { iSplitR "†lic"; [|iLeft; iFrame "†lic"].
      rewrite !own_loc_na_vec_cons !shift_lblock_assoc own_loc_na_vec_nil. iFrame. }
    iIntros "_". wp_pures.

    iDestruct "Post" as (????????) "(H1 & H2 & H3 & H4 & % & CASE)".

    destruct (decide (keyv1 = keyv)) as [->|NEQkeyv1].
    - rewrite bool_decide_true; [|done]. iApply ("HΦ" $! (Some dval1)).
      simpl. iFrame "⊒V1 lc↦ lc₁↦ H1 H2 H3 H4". iSplit; last iSplit.
      { repeat iExists _. iFrame "Hγg HInv Tl Iγh HMl₁ ⊒Mh0@V0' ⊒M@V0' keyv↪γ". iSplitL; [|done].
        iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. solve_lat. }
      { iPureIntro. rewrite decide_True in H; [|lia].
        des. split_and!; try done. clear -LeV0V0' LeV0'Vl1V1. solve_lat. }
      iEval (rewrite decide_True; [|lia]) in "CASE". iFrame "CASE".
    - rewrite bool_decide_false; [|lia]. iApply ("HΦ" $! None).
      simpl. iFrame "⊒V1 lc↦ lc₁↦ H1 H2 H3 H4". iSplit; last iSplit.
      { repeat iExists _. iFrame "Hγg HInv Tl Iγh HMl₁ ⊒Mh0@V0' ⊒M@V0' keyv↪γ"; iSplitL; [|done].
        iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. solve_lat. }
      { iPureIntro. rewrite decide_False in H; [|lia].
        des. split_and!; try done. clear -LeV0V0' LeV0'Vl1V1. solve_lat. }
      iEval (rewrite decide_False; [|lia]) in "CASE". iFrame "CASE". }

  (* Perform physical deletion *)
  rewrite (bool_decide_false (loc_to_tagged_loc np' = loc_to_tagged_loc nf)); last first.
  { unfold not. intros. destruct np', nf. inversion H. subst b0 z0. done. }
  wp_pures. rewrite shift_0. wp_read. wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_read.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_bind (casʳᵉˡ(_,_,_))%E.
  iDestruct "CASE" as "[[_ Post]|[_ [[_ %Contra]|%Contra]]]"; try lia. iClear "IH2".

  (* Inv access 2 *)
  iInv "HInv" as ">H" "Hclose".
  iDestruct "H" as (γkn2 γr2 γp2 γgn2 lb2 ub2 kN2 nodes2 LP2 LPN2) "(%NG2 & Hγg' & Hγr2 &
    Hγkn2 & Hγp2 & Hγgn2 & HkN2 & Hnodes2 & HLP2 & HLnode2 & #TNG2 & (%VALdom2 & %VALLP2 &
    %SubLPN2NG2 & %LPl2 & %LTlb2ub2))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn2 γr2 γp2 γgn2 lb2 ub2. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tnp") as %INnpnodes2.
  iDestruct (big_sepS_delete with "Hnodes2") as "[H Hnodes2]"; [exact INnpnodes2|].
  iDestruct "H" as (? γls2 El2 omol2 mol2 keyv2 dval2 Vb2 Vk2 genk2 γw2)
    "(Ml2● & omol2↦ & #HMl2 & #HMl2₁ & %COND_dval2 & Hγw2 & #Tγl2 & RESl2 & Linkl2 & LastLinkl2)".
  iDestruct (NodeTracked'_agree_1 with "Tnp Tγl2") as %<-. iClear "Tγl2".
  iDestruct (OmoAuth_Linearizable with "Ml2●") as %OMO_GOODl2.
  iDestruct (OmoSnapOmo_get with "Ml2●") as "#Ml2◯".
  iDestruct (OmoAuth_omo_nonempty with "Ml2●") as %Nomol2.
  have NZomol2 : length omol2 ≠ 0 by destruct omol2.

  iAssert (SeenEdges lip.(node) {[0]})%I with "[]" as "#⊒Mnp".
  { iDestruct "Post" as (????????) "(_ & _ & _ & _ & _ & CASE)".
    destruct (decide (keyv = keyv1)).
    - iEval (rewrite decide_True; [|lia]) in "CASE".
      iDestruct "CASE" as (??) "(_ & _ &_ & _ & _ & (%& Tnp' & ⊒Mnp))".
      iDestruct (NodeTracked'_agree_2 with "Tnp Tnp'") as %<-.
      iClear "Tnp'". iFrame "⊒Mnp".
    - iEval (rewrite decide_False; [|lia]) in "CASE".
      iDestruct "CASE" as (????????) "(_ & _ & Tnp' & ⊒Mnp & _)".
      iDestruct (NodeTracked'_agree_2 with "Tnp Tnp'") as %<-.
      iClear "Tnp'". iFrame "⊒Mnp". }

  iDestruct "⊒Mnp" as (iMnp) "[⊒iMnp COND_iMnp]".
  wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅
    with "[$Ml2● $omol2↦ $⊒iMnp $⊒V1]"); try done; [solve_ndisj|].
  iIntros (b2 el2 genl2 vl2 Vl2 V2 mol2' omol2' eVl2 eVln2)
    "(Pures & _ & #el2✓eVl2 & #eln2✓eVln2 & Ml2● & #⊒V2 & #⊒Mnp'@V2 & omol2↦ & CASE)".
  iDestruct "Pures" as %(Eqgenl2 & eVl2EV & LeV1V2).
  iDestruct "CASE" as "[(Pures & _) | [Pures Vw2]]".
  { (* CAS failed, retry find operation *)
    iDestruct "Pures" as %(-> & NEqvl2 & -> & Homol2 & eVln2EV & eVln2SYNC).
    iDestruct (big_sepS_delete_2 with "[Ml2● omol2↦ Hγw2 RESl2 Linkl2 LastLinkl2] Hnodes2") as "Hnodes2".
    { repeat iExists _. iFrame "Ml2● omol2↦ RESl2 HMl2 HMl2₁ Tnp".
      rewrite Homol2 omo_insert_r_write_op. iFrame "Hγw2 Linkl2 LastLinkl2". done. }

    iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 HkN2 HLP2 HLnode2 Hnodes2 Hγgn2]") as "_";
      [by repeat iExists _; iFrame "∗#"|].
    iModIntro. wp_if. wp_if.

    wp_apply (wp_delete _ _ _ _ [ #np; #nf; #np'; #(bool_decide (keyv1 = keyv))]%V
      with "[lic↦ lic₁↦ lic₂↦ lic₃↦ †lic]"); [solve_ndisj|simpl;lia|..].
    { iSplitR "†lic"; [|iLeft; iFrame "†lic"].
      rewrite !own_loc_na_vec_cons !shift_lblock_assoc own_loc_na_vec_nil. iFrame. }
    iIntros "_". wp_seq.

    iDestruct (view_at_elim with "⊒V0' PATH✓") as "PATH✓".
    iApply ("IH1" with "lc↦ lc₁↦ [PATH✓] HΦ").
    iExists (Link γh eh),(Link γh eh),eVh,eVh. iExists 0%Z,0%Z,[(l,lb)],lb. iSplitL.
    { iDestruct "PATH✓" as "(H1 & H2 & H3)". iSplitL "H1"; last iSplitL "H2".
      - iApply (PathConsistency_mono with "H1"); [|done].
        rewrite -(take_drop 1 p). exists (drop 1 p).
        erewrite take_S_r; [|done]. rewrite take_0. simplify_list_eq. done.
      - iApply big_sepL_singleton.
        iDestruct (big_sepL_lookup _ _ 0 with "H2") as "H"; [done|]. iFrame "H".
      - iDestruct (big_sepL2_lookup with "H3") as "H"; [exact Hp|done|].
        iApply big_sepL2_singleton. iFrame "H". }
    iSplit; [done|]. simpl. iFrame "eh✓eVh Tl eh↦ₗγnl".
    iSplit; last iSplit; last iSplit; last iSplit; try done.
    - iIntros (?????). des. by destruct i.
    - iIntros (i????). by destruct i.
    - iSplit; [|done]. iSplit; [|done]. iExists _,_. iFrame "HMl₁". }

  iDestruct "Pures" as %(-> & -> & ->).
  iDestruct "Vw2" as (Vw2 (Eqmol2 & Homol2 & eVln2EV & eVln2SYNC & LeVl2Vw2 &
    NEqVl2Vw2 & NLeV2Vl2 & NEqV1V2 & LeV2Vw2)) "_".

  iClear "Linkl1". destruct (decide (keyv2 = ub)) as [->|NEQkeyv2ub].
  { iEval (rewrite decide_False; [|lia]) in "Linkl2".
    iDestruct "Linkl2" as (?) "[#EINFO [%Homol2wr %eVlEV]]".
    rewrite omo_write_op_length Homol2wr /= in Eqgenl2. inversion Eqgenl2. subst el2.
    iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-.
    rewrite eVl2EV in eVlEV. inversion eVlEV. }
  iEval (rewrite decide_True; [|lia]) in "Linkl2". iDestruct "Linkl2" as "#Linkl2".

  (* Prove that `np` is in the latest path LP2 *)
  iDestruct "LastLinkl2" as (elf2 ???) "(#elf2✓eVlf2 & [%LASTelf2 %eVlf2EV] & np↪γp)".
  rewrite last_lookup' -omo_write_op_length Eqgenl2 in LASTelf2.
  inversion LASTelf2. subst elf2. clear LASTelf2.
  iDestruct (OmoEinfo_agree with "el2✓eVl2 elf2✓eVlf2") as %<-. iClear "elf2✓eVlf2".
  rewrite eVl2EV in eVlf2EV. inversion eVlf2EV. subst oloc0 tval. clear eVlf2EV. simpl.
  iDestruct (ghost_map_lookup with "Hγp2 np↪γp") as %npLPN2.
  apply lookup_gset_to_gmap_Some in npLPN2 as [npLP2%VALLP2 _].
  apply elem_of_list_lookup in npLP2 as [idxnp LP2idxnp].

  (* Prove that all later nodes in `Ln` are also in `LP2` *)
  iAssert (⌜ drop (S pidx) Ln.*1 = drop (S idxnp) (take (idxnp + length Ln - pidx) LP2) ⌝)%I
    with "[HLnode2 Hnodes2 HLP2 Hγw2 Hγr2 Ml2●]" as %EQLnLP2.
  { clear Ln0 INCLLn LTLASTLnkeyv1 LASTp Hp. iClear "HMLn".
    iInduction Ln as [|lz Ln] "IH" using rev_ind forall (p EQLn Hpidx LTpidx); [done|].
    destruct p using rev_ind; [done|]. clear IHp.
    rewrite !app_length /= in EQLn. apply lookup_lt_Some in Lnpidx as LTpidxLn. rewrite app_length /= in LTpidxLn.
    destruct (decide (pidx = length Ln)) as [->|NEQpidx].
    { iPureIntro. rewrite drop_ge; [|by rewrite fmap_length app_length /=; lia].
      rewrite app_length /= (_: idxnp + (length Ln + 1) - length Ln = S idxnp); [|lia].
      rewrite drop_ge; [done|]. rewrite take_length. lia. }

    do 2 (rewrite drop_app_le; [|lia]). iDestruct (big_sepL2_snoc with "LDLn") as "[LDLn' _]".
    rewrite !lookup_app_l in Lnpidx,Hpidx; try lia.
    iDestruct ("IH" with "[]") as "IH'"; [done|].
    iDestruct ("IH'" $! p with "[] [] [] [] LDLn' HLnode2 Hnodes2 HLP2 Hγw2 Hγr2 Ml2●") as %EQdrop.
    { iPureIntro. lia. } { done. } { iPureIntro. lia. }
    { iModIntro. iIntros (?????). des. iApply ("Ln✓" $! i li lz0 lz').
      iPureIntro. apply lookup_lt_Some in H1 as LT. split_and!; (rewrite lookup_app_l; [done|lia]). }
    iClear "IH IH' IH1".

    have [lzf Hlzf] : is_Some (last Ln).
    { rewrite last_is_Some. unfold not. intros. subst Ln. done. }

    destruct (decide (pidx = length Ln - 1)) as [->|NEQpidx'].
    - (* Base case: current node is first logically deleted node *)
      destruct (le_lt_dec (length LP2) (S idxnp)) as [LE|LT].
      { apply lookup_lt_Some in LP2idxnp as LTidxnp.
        iDestruct "HLnode2" as (??) "[#HMLnode₁ %LASTLP2]".
        rewrite last_lookup' (_: length LP2 - 1 = idxnp) in LASTLP2; [|lia].
        rewrite LP2idxnp in LASTLP2. inversion LASTLP2. subst Lnode. clear LASTLP2.
        iDestruct (meta_agree with "HMl2₁ HMLnode₁") as %[[-> ->]%pair_inj <-]%pair_inj. lia. }

      rewrite -lookup_lt_is_Some in LT. destruct LT as [npn Hnpn].
      iDestruct (big_sepL_lookup with "HLP2") as "H"; [exact LP2idxnp|].
      iDestruct ("H" with "[]") as "H".
      { iPureIntro. rewrite (_: (idxnp + 1) = S idxnp); [done|lia]. }

      iDestruct "H" as (????????????) "(%&%&%&%& #Tnp' & _ & #EINFO & %EV & _ & #HMnp & Hγw & %LASTesl & _)".
      iDestruct (meta_agree with "HMl2 HMnp") as %[<- <-]%pair_inj. iClear "HMnp".
      iDestruct (NodeTracked'_agree_2 with "Tnp Tnp'") as %<-. iClear "Tnp'".
      iDestruct (mono_list_auth_own_agree with "Hγw2 Hγw") as %[_ <-].
      rewrite last_lookup' -omo_write_op_length Eqgenl2 in LASTesl. inversion LASTesl. subst elf. clear LASTesl.
      iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
      rewrite eVl2EV in EV. inversion EV. subst npn tval. clear EV.

      iDestruct ("Ln✓" $! (length Ln - 1) lip (np, zp) lz with "[]") as "H".
      { iPureIntro. split_and!. 1,2: rewrite lookup_app_l; [done|lia].
        rewrite Nat.sub_add; [|lia]. rewrite lookup_app_1_eq. done. }
      iDestruct "H" as (??) "[EINFO %EV]".
      iDestruct (OmoEinfo_agree with "lip✓eVlp EINFO") as %<-. iClear "EINFO".
      rewrite eVlpEV in EV. inversion EV. subst np' tval. clear EV.

      iPureIntro. rewrite (_: S (length Ln - 1) = length Ln.*1); [|rewrite fmap_length;lia].
      rewrite fmap_app drop_app_length app_length /=.
      rewrite (_: idxnp + (length Ln + 1) - (length Ln - 1) = idxnp + 2); [|lia].
      erewrite (drop_S (take _ _)); last first. { rewrite lookup_take_Some. split; [|lia]. done. }
      rewrite (drop_ge (take _ _)); [|by rewrite take_length; lia]. done.
    - (* Inductive case *)
      apply (f_equal ((!!) (length Ln - pidx - 2))) in EQdrop as Hlookup.
      rewrite !lookup_drop (_: S pidx + (length Ln - pidx - 2) = length Ln - 1) in Hlookup; [|lia].
      rewrite list_lookup_fmap -last_lookup' Hlzf in Hlookup.
      rewrite (_: S idxnp + (length Ln - pidx - 2) = idxnp + length Ln - pidx - 1) in Hlookup; [|lia].
      symmetry in Hlookup. rewrite lookup_take_Some in Hlookup. destruct Hlookup as [Hlookup _].

      rewrite last_lookup' in Hlzf.
      have [pf Hpf] : is_Some (p !! (length Ln - 1)) by rewrite lookup_lt_is_Some; apply lookup_lt_Some in Hlookup; lia.
      iDestruct (big_sepL2_lookup with "LDLn'") as "H".
      { rewrite lookup_drop. rewrite (_: length Ln - 1 = S pidx + (length Ln - pidx - 2)) in Hpf; [|lia]. done. }
      { rewrite lookup_drop. rewrite (_: length Ln - 1 = S pidx + (length Ln - pidx - 2)) in Hlzf; [|lia]. done. }
      iDestruct "H" as (eVlpf ?) "(#pf✓eVlpf & WR & %eVlpfEV)".

      (* Prove that LP2 also has next element *)
      destruct (le_lt_dec (length LP2) (idxnp + length Ln - pidx)) as [LE|LT].
      { (* Contradiction *)
        apply lookup_lt_Some in Hlookup as LT'.
        iDestruct "HLnode2" as (??) "[#HMLnode₁ %LASTLP2]".
        rewrite last_lookup' (_: length LP2 - 1 = idxnp + length Ln - pidx - 1) in LASTLP2; [|lia].
        rewrite Hlookup in LASTLP2. inversion LASTLP2. subst Lnode. clear LASTLP2.

        destruct (decide (np = lzf.1)) as [->|NEQnp].
        { iDestruct (meta_agree with "HMl2₁ HMLnode₁") as %[[-> ->]%pair_inj <-]%pair_inj. lia. }
        iDestruct "WR" as (???) "(Tlzf & HMlzf & Hγw◯ & %pfIN)".
        destruct (decide (pf.(node) = lip.(node))) as [->|NEQpf].
        { by iDestruct (NodeTracked'_agree_1 with "Tnp Tlzf") as %->. }
        iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tlzf") as %lzfIN.
        iDestruct (big_sepS_elem_of _ _ pf.(node) with "Hnodes2") as "H"; [set_solver +lzfIN NEQpf|].
        iDestruct "H" as (???????????) "(_ & _ & #HMlzf' & #HMlzf₁ & _ & Hγw & #Tlzf' & _ & #Link & _)".
        iDestruct (NodeTracked'_agree_1 with "Tlzf Tlzf'") as %<-. iClear "Tlzf'".
        iDestruct (meta_agree with "HMlzf HMlzf'") as %[<- <-]%pair_inj. iClear "HMlzf'".
        iDestruct (meta_agree with "HMLnode₁ HMlzf₁") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMLnode₁".

        iEval (rewrite decide_False; [|lia]) in "Link". iDestruct "Link" as (?) "[EINFO [%Hwr %EV]]".
        rewrite elem_of_list_lookup in pfIN. destruct pfIN as [i Hi].
        iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDX"; [exact Hi|].
        iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hi'.
        rewrite Hwr in Hi'. destruct i; [|done]. inversion Hi'.
        iDestruct (OmoEinfo_agree with "pf✓eVlpf EINFO") as %<-. rewrite EV in eVlpfEV. inversion eVlpfEV. }

      rewrite -lookup_lt_is_Some in LT. destruct LT as [n Hn].
      iDestruct (big_sepL_lookup with "HLP2") as "H"; [exact Hlookup|].
      iDestruct ("H" with "[]") as "H". { iPureIntro. rewrite Nat.sub_add; [|lia]. done. }

      iDestruct "H" as (????????????) "(%&%&%&%& #Tlzf & _ & #EINFO & %EV & _ & #HMlzf & Hγw & %LASTesl & _)".
      iAssert (⌜ last esl = Some pf.(eid) ⌝)%I with "[-]" as %LASTesl'.
      { destruct (decide (np = lzf.1)) as [->|NEQnp].
        - iDestruct (meta_agree with "HMl2 HMlzf") as %[<- <-]%pair_inj. iClear "HMlzf".
          iDestruct (NodeTracked'_agree_2 with "Tnp Tlzf") as %<-. iClear "Tlzf".
          iDestruct (mono_list_auth_own_agree with "Hγw2 Hγw") as %[_ <-].
          iDestruct "WR" as (???) "(Tlzf & #HMlzf & Hγw2◯ & %pfIN)".
          iDestruct (meta_agree with "HMl2 HMlzf") as %[<- <-]%pair_inj. iClear "HMlzf".

          rewrite elem_of_list_lookup in pfIN. destruct pfIN as [i Hi].
          iDestruct (mono_list_idx_own_get with "Hγw2◯") as "IDX"; [exact Hi|].
          iDestruct (mono_list_auth_idx_lookup with "Hγw2 IDX") as %Hi'.

          destruct (decide (i = length omol2 - 1)) as [->|NEQi].
          { iPureIntro. rewrite last_lookup' -omo_write_op_length. done. }
          have [e He] : is_Some (omo_write_op omol2 !! (S i)).
          { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hi'. rewrite omo_write_op_length in NEQi. lia. }

          iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact He|].
          iDestruct "H" as (????????) "(_ & _ & _ & CASE & _)".
          iDestruct "CASE" as (???) "(IDX' & EINFO' & %EV')".
          iDestruct (mono_list_idx_agree with "IDX IDX'") as %<-. iClear "IDX'".
          iDestruct (NodeTracked'_agree_2 with "Tnp Tlzf") as %<-.
          iDestruct (OmoEinfo_agree with "pf✓eVlpf EINFO'") as %<-.
          rewrite eVlpfEV in EV'. inversion EV'.
        - iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tlzf") as %lzfIN.
          destruct (decide (γl = lip.(node))) as [->|NEQγl].
          { by iDestruct (NodeTracked'_agree_1 with "Tnp Tlzf") as %->. }
          iDestruct (big_sepS_elem_of _ _ γl with "Hnodes2") as "H"; [set_solver +lzfIN NEQγl|].
          iDestruct "H" as (???????????) "(Ml● & _ & #HMlzf' & #HMlzf₁ & _ & Hγw' & Tlzf' & _ & Link & _)".
          iDestruct (NodeTracked'_agree_1 with "Tlzf Tlzf'") as %<-. iClear "Tlzf'".
          iDestruct (meta_agree with "HMlzf HMlzf'") as %[<- <-]%pair_inj. iClear "HMlzf'".
          iDestruct (mono_list_auth_own_agree with "Hγw Hγw'") as %[_ ->].

          iDestruct "WR" as (???) "(Tlzf' & HMlzf' & Hγw◯ & %pfIN)".
          iDestruct (meta_agree with "HMlzf HMlzf'") as %[<- <-]%pair_inj. iClear "HMlzf'".
          iDestruct (NodeTracked'_agree_2 with "Tlzf Tlzf'") as %<-. iClear "Tlzf'".

          rewrite elem_of_list_lookup in pfIN. destruct pfIN as [i Hi].
          iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDX"; [exact Hi|].
          iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hi'.
          iDestruct (logical_deletion_last_message with "Hγw Link pf✓eVlpf") as %LAST; try done.
          rewrite elem_of_list_lookup. by eexists. }

      rewrite LASTesl in LASTesl'. inversion LASTesl'. subst elf. clear LASTesl'.
      iDestruct "WR" as (???) "(Tlzf' & HMlzf' & Hγw◯ & %pfIN)".
      iDestruct (meta_agree with "HMlzf HMlzf'") as %[<- <-]%pair_inj. iClear "HMlzf'".
      iDestruct (NodeTracked'_agree_2 with "Tlzf Tlzf'") as %->. iClear "Tlzf'".
      iDestruct (OmoEinfo_agree with "pf✓eVlpf EINFO") as %<-. iClear "EINFO".
      rewrite EV in eVlpfEV. inversion eVlpfEV. subst n tval. clear eVlpfEV.
      rename EV into eVlpfEV.

      iDestruct ("Ln✓" $! (length Ln - 1) pf lzf lz with "[]") as "H".
      { iPureIntro. split_and!. 1,2: rewrite lookup_app_l; [done|lia].
        rewrite Nat.sub_add; [|lia]. rewrite lookup_app_1_eq. done. }
      iDestruct "H" as (??) "[EINFO %EV]".
      iDestruct (OmoEinfo_agree with "pf✓eVlpf EINFO") as %<-. iClear "EINFO".
      rewrite eVlpfEV in EV. inversion EV. subst n' tval. clear EV.

      iPureIntro. rewrite fmap_app drop_app_le; [|by rewrite fmap_length; lia].
      rewrite app_length /= (_: idxnp + (length Ln + 1) - pidx = S (idxnp + length Ln - pidx)); [|lia].
      erewrite take_S_r; [|done]. rewrite drop_app_le; last first.
      { rewrite take_length. apply lookup_lt_Some in Hn. lia. }
      rewrite EQdrop. done. }

  (* Prove that there are some logically deleted nodes between prev and curr *)
  iAssert (⌜ pidx ≠ length p - 1 ⌝)%I with "[-]" as %NEQpdixLAST.
  { iIntros (?). subst pidx. rewrite -last_lookup' LASTp in Hpidx. inversion Hpidx. subst lip. clear Hpidx.
    iDestruct (OmoEinfo_agree with "lif✓eVlf lip✓eVlp") as %<-. iClear "lip✓eVlp".
    rewrite eVlfEV in eVlpEV. inversion eVlpEV. done. }

  iAssert (⌜ LP2 !! (idxnp + length Ln - pidx)%nat = Some nf ⌝)%I with "[-]" as %LP2nf.
  { have [lzf Hlzf] : is_Some (last Ln). { rewrite last_is_Some. unfold not. intros. subst Ln. done. }
    apply (f_equal ((!!) (length Ln - pidx - 2))) in EQLnLP2 as Hlookup.
    rewrite lookup_drop (_: S pidx + (length Ln - pidx - 2) = length Ln - 1) in Hlookup; [|lia].
    rewrite list_lookup_fmap -last_lookup' Hlzf in Hlookup. symmetry in Hlookup.
    rewrite lookup_drop lookup_take_Some in Hlookup. destruct Hlookup as [Hlookup _].
    rewrite (_: S idxnp + (length Ln - pidx - 2) = idxnp + length Ln - pidx - 1) in Hlookup; [|lia].
    apply lookup_lt_Some in Hlookup as LTLP2.

    rewrite !last_lookup' in LASTp Hlzf. rewrite EQLn in LASTp.
    iDestruct (big_sepL2_lookup with "LDLn") as "H".
    { rewrite lookup_drop. rewrite (_: length Ln - 1 = S pidx + (length Ln - 1 - S pidx)) in LASTp; [|lia]. done. }
    { rewrite lookup_drop. rewrite (_: length Ln - 1 = S pidx + (length Ln - 1 - S pidx)) in Hlzf; [|lia]. done. }
    iDestruct "H" as (??) "(lif✓eVl & WR & %EV)".
    iDestruct (OmoEinfo_agree with "lif✓eVlf lif✓eVl") as %<-. iClear "lif✓eVl".
    rewrite eVlfEV in EV. inversion EV. subst n' tvalf. clear EV.

    destruct (le_lt_dec (length LP2) (idxnp + length Ln - pidx)) as [LE|LT].
    - rewrite (_: idxnp + length Ln - pidx - 1 = length LP2 - 1) in Hlookup; [|lia].
      iDestruct "HLnode2" as (??) "[#HMLnode₁ %LASTLP2]".
      rewrite last_lookup' Hlookup in LASTLP2. inversion LASTLP2. subst Lnode. clear LASTLP2.

      destruct (decide (np = lzf.1)) as [->|NEQnp].
      { iDestruct (meta_agree with "HMl2₁ HMLnode₁") as %[[-> ->]%pair_inj <-]%pair_inj. lia. }

      iDestruct "WR" as (???) "(Tlzf & HMlzf & Hγw◯ & %pfIN)".
      destruct (decide (lif.(node) = lip.(node))) as [->|NEQlif].
      { by iDestruct (NodeTracked'_agree_1 with "Tnp Tlzf") as %->. }
      iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tlzf") as %lzfIN.
      iDestruct (big_sepS_elem_of _ _ lif.(node) with "Hnodes2") as "H"; [set_solver +lzfIN NEQlif|].
      iDestruct "H" as (???????????) "(_ & _ & #HMlzf' & #HMlzf₁ & _ & Hγw & #Tlzf' & _ & Link & _)".
      iDestruct (NodeTracked'_agree_1 with "Tlzf Tlzf'") as %<-. iClear "Tlzf'".
      iDestruct (meta_agree with "HMlzf HMlzf'") as %[<- <-]%pair_inj. iClear "HMlzf'".
      iDestruct (meta_agree with "HMLnode₁ HMlzf₁") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMLnode₁".

      rewrite elem_of_list_lookup in pfIN. destruct pfIN as [i Hi].
      iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDX"; [exact Hi|].
      iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hi'.
      iEval (rewrite decide_False; [|lia]) in "Link".
      iDestruct "Link" as (?) "[#EINFO [%Hwr %EV]]".
      rewrite Hwr in Hi'. destruct i; [|done]. inversion Hi'.
      iDestruct (OmoEinfo_agree with "lif✓eVlf EINFO") as %<-.
      rewrite EV in eVlfEV. inversion eVlfEV.
    - rewrite -lookup_lt_is_Some in LT. destruct LT as [n Hn].
      iDestruct (big_sepL_lookup with "HLP2") as "H"; [exact Hlookup|].
      iDestruct ("H" with "[]") as "H". { iPureIntro. rewrite Nat.sub_add; [|lia]. done. }
      iDestruct "H" as (????????????) "(%&%&%&%& #Tlzf & _ & #EINFO & %EV & _ & #HMlzf & Hγw & %LASTesl & _)".

      (* FIXME: almost same proof as before *)
      iAssert (⌜ last esl = Some lif.(eid) ⌝)%I with "[-]" as %LASTesl'.
      { destruct (decide (np = lzf.1)) as [->|NEQnp].
        - iDestruct (meta_agree with "HMl2 HMlzf") as %[<- <-]%pair_inj. iClear "HMlzf".
          iDestruct (NodeTracked'_agree_2 with "Tnp Tlzf") as %<-. iClear "Tlzf".
          iDestruct (mono_list_auth_own_agree with "Hγw2 Hγw") as %[_ <-].
          iDestruct "WR" as (???) "(Tlzf & #HMlzf & Hγw2◯ & %lifIN)".
          iDestruct (meta_agree with "HMl2 HMlzf") as %[<- <-]%pair_inj. iClear "HMlzf".

          rewrite elem_of_list_lookup in lifIN. destruct lifIN as [i Hi].
          iDestruct (mono_list_idx_own_get with "Hγw2◯") as "IDX"; [exact Hi|].
          iDestruct (mono_list_auth_idx_lookup with "Hγw2 IDX") as %Hi'.

          destruct (decide (i = length omol2 - 1)) as [->|NEQi].
          { iPureIntro. rewrite last_lookup' -omo_write_op_length. done. }
          have [e He] : is_Some (omo_write_op omol2 !! (S i)).
          { rewrite lookup_lt_is_Some. apply lookup_lt_Some in Hi'. rewrite omo_write_op_length in NEQi. lia. }

          iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact He|].
          iDestruct "H" as (????????) "(_ & _ & _ & CASE & _)".
          iDestruct "CASE" as (???) "(IDX' & EINFO' & %EV')".
          iDestruct (mono_list_idx_agree with "IDX IDX'") as %<-. iClear "IDX'".
          iDestruct (NodeTracked'_agree_2 with "Tnp Tlzf") as %->.
          iDestruct (OmoEinfo_agree with "lif✓eVlf EINFO'") as %<-.
          rewrite eVlfEV in EV'. inversion EV'.
        - iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tlzf") as %lzfIN.
          destruct (decide (γl = lip.(node))) as [->|NEQγl].
          { by iDestruct (NodeTracked'_agree_1 with "Tnp Tlzf") as %->. }
          iDestruct (big_sepS_elem_of _ _ γl with "Hnodes2") as "H"; [set_solver +lzfIN NEQγl|].
          iDestruct "H" as (???????????) "(Ml● & _ & #HMlzf' & #HMlzf₁ & _ & Hγw' & Tlzf' & _ & Link & _)".
          iDestruct (NodeTracked'_agree_1 with "Tlzf Tlzf'") as %<-. iClear "Tlzf'".
          iDestruct (meta_agree with "HMlzf HMlzf'") as %[<- <-]%pair_inj. iClear "HMlzf'".
          iDestruct (mono_list_auth_own_agree with "Hγw Hγw'") as %[_ ->].

          iDestruct "WR" as (???) "(Tlzf' & HMlzf' & Hγw◯ & %lifIN)".
          iDestruct (meta_agree with "HMlzf HMlzf'") as %[<- <-]%pair_inj. iClear "HMlzf'".
          iDestruct (NodeTracked'_agree_2 with "Tlzf Tlzf'") as %<-. iClear "Tlzf'".

          rewrite elem_of_list_lookup in lifIN. destruct lifIN as [i Hi].
          iDestruct (mono_list_idx_own_get with "Hγw◯") as "IDX"; [exact Hi|].
          iDestruct (mono_list_auth_idx_lookup with "Hγw IDX") as %Hi'.
          iDestruct (logical_deletion_last_message with "Hγw Link lif✓eVlf") as %LAST; try done.
          rewrite elem_of_list_lookup. by eexists. }

      rewrite LASTesl in LASTesl'. inversion LASTesl'. subst elf. clear LASTesl'.
      iDestruct "WR" as (???) "(Tlzf' & HMlzf' & Hγw◯ & %lifIN)".
      iDestruct (meta_agree with "HMlzf HMlzf'") as %[<- <-]%pair_inj. iClear "HMlzf'".
      iDestruct (NodeTracked'_agree_2 with "Tlzf Tlzf'") as %->. iClear "Tlzf'".
      iDestruct (OmoEinfo_agree with "lif✓eVlf EINFO") as %<-. iClear "EINFO".
      rewrite EV in eVlfEV. inversion eVlfEV. subst n tval. clear EV.
      iPureIntro. done. }

  (* Update the invariant *)
  iDestruct "PATH✓" as "#PATH✓".
  iDestruct (OmoLt_get_append_w _ _ _ _ _ _ (length El2) with "[Ml2●] el2✓eVl2") as "#el2<eln2".
  { rewrite -lookup_omo_wr_event in Eqgenl2. eapply lookup_omo_event_valid in Eqgenl2; [|done].
    unfold not. intros. subst el2. rewrite lookup_lt_is_Some in Eqgenl2. lia. }
  { rewrite Homol2. iFrame. }
  iPoseProof "Tnp" as "[Tnp' _]".
  iDestruct (ShadowedBy_overwrite with "Tnp' el2<eln2") as "#el2←eln2".
  iMod (physical_deletion_LP_update with "HkN2 HLP2 HLnode2 Hnodes2 Hγr2 Hγp2 Hγkn2 [] HMl2 HMl2₁ Hγw2 Tnp
    Linkl2 el2←eln2 el2✓eVl2 eln2✓eVln2") as (LPN2' ????) "(HkN2 & HLP2' & #HLnode2' & Hnodes2 & Hγr2 & Hγp2 &
    Hγkn2 & Hγw2 & #Tnf' & #eln2↦ₗγnf & #HMnf₁ & #ICEkeyv2 & #BIG_ICE & [%VALLP2' %SubLPN2'LPN2])".
  { done. } { done. } { exact LP2nf. } { lia. }
  { rewrite last_lookup' -omo_write_op_length Eqgenl2. done. }
  { eexists. rewrite eVl2EV. done. } { rewrite eVln2EV. done. } { solve_lat. }
  { iApply big_sepL_forall. iIntros (idx n Hn).
    rewrite -EQLnLP2 lookup_drop in Hn.
    destruct (Ln !! (S pidx + idx)) eqn:HLn; [|by rewrite list_lookup_fmap HLn in Hn].
    rewrite list_lookup_fmap HLn in Hn. destruct p0 as [? z]. inversion Hn. subst l0. clear Hn.
    have [li Hli] : is_Some (p !! (S pidx + idx)). { rewrite lookup_lt_is_Some. apply lookup_lt_Some in HLn. lia. }
    iDestruct (big_sepL2_lookup with "LDLn") as "H"; [by rewrite lookup_drop..|].
    iDestruct "H" as (??) "(#EINFO & #WR & %EV)".
    iDestruct "WR" as (???) "(T & HM & Hγw◯ & %liIN)".

    have [Vm EV'] : ∃ Vm, loc_event_msg eVl.(type) = (#(Some n' &ₜ 1), Vm).
    { destruct (loc_event_msg eVl.(type)). simpl in EV. subst v. by eexists. }
    clear EV. rename EV' into EV.

    iAssert (⌜ Vm ⊑ Vw2 ⌝)%I with "[-]" as %LeVmVw2.
    { iDestruct "PATH✓" as "(_ & _ & BIG)".
      iEval (rewrite big_sepL2_lookup; [|exact Hli|done]) in "BIG".
      iDestruct "BIG" as (?) "(_ & EINFO' & _ & Seen)".
      rewrite !view_at_objective_iff.
      iDestruct (OmoEinfo_agree with "EINFO EINFO'") as %<-. iClear "EINFO'".
      rewrite EV /=. iDestruct (view_at_unfold with "Seen") as "LeVmV0'".
      rewrite monPred_at_in. iDestruct "LeVmV0'" as %LeVmV0'.
      iPureIntro. solve_lat. }

    rewrite elem_of_list_lookup in liIN. destruct liIN as [i Hi].
    iDestruct (mono_list_lb_own_le (take (S i) esl) with "Hγw◯") as "Hγw◯'"; [by apply prefix_take|].

    repeat iExists _. iFrame "T HM Hγw◯' EINFO". iPureIntro. rewrite EV. split; [|done].
    apply lookup_lt_Some in Hi as LTi. rewrite last_lookup' take_length Nat.min_l; [|lia].
    rewrite lookup_take_Some. split; [|lia]. rewrite (_: S i - 1 = i); [|lia]. done. }
  iDestruct (meta_agree with "HMl1₁ HMnf₁") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMnf₁".
  iDestruct (NodeTracked'_agree_2 with "Tnf Tnf'") as %<-. iClear "Tnf'".

  (* Close the invariant *)
  iDestruct (big_sepS_delete_2 with "[Ml2● omol2↦ RESl2 Hγw2 np↪γp] Hnodes2") as "Hnodes2".
  { iDestruct (mono_list_lb_own_get with "Hγw2") as "#Hγw2◯".
    repeat iExists _. iFrame "Ml2● omol2↦ HMl2 HMl2₁ RESl2 Tnp".
    rewrite Homol2 omo_append_w_write_op. iFrame "Hγw2". iSplitR; [done|]. iSplitR.
    - rewrite (@decide_True _ (keyv2 ≠ ub)); [|lia]. iApply big_sepL_snoc. iFrame "Linkl2".
      repeat iExists _. iFrame "eln2✓eVln2 HMl1₁ Tnf eln2↦ₗγnf BIG_ICE". iSplit.
      { iDestruct (view_at_mono_2 _ Vw2 with "⊒Mnp'@V2") as "⊒Mnp'@Vw2"; [solve_lat|].
        iApply (OmoEview_mono_obj with "⊒Mnp'@Vw2"); set_solver-. }
      iSplit. { iPureIntro. rewrite eVln2EV. split; [done|]. by left. }
      rewrite {1}(_: length (omo_write_op omol2) = S (length (omo_write_op omol2) - 1));
        [|by rewrite -omo_write_op_length; lia].
      iSplit; last iSplit.
      + rewrite -omo_write_op_length.
        iDestruct (mono_list_idx_own_get (length omol2 - 1)%nat with "Hγw2◯") as "IDX".
        { rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in Eqgenl2. }

        repeat iExists _. iFrame "IDX el2✓eVl2". iPureIntro. rewrite eVl2EV. done.
      + des. destruct (last Ln) eqn:LASTLn; [|by rewrite fmap_last LASTLn in LTLASTLnkeyv1].
        destruct p0 as [n z]. rewrite fmap_last LASTLn in LTLASTLnkeyv1. inversion LTLASTLnkeyv1. subst z. clear LTLASTLnkeyv1.
        iDestruct (big_sepL_lookup with "HMLn") as (??) "HMl2₁'"; [exact Lnpidx|]. simpl.
        iDestruct (meta_agree with "HMl2₁ HMl2₁'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMl2₁'".
        iPureIntro. split; [solve_lat|].
        rewrite last_lookup' in LASTLn.
        eapply (monotone_le _ pidx) in LASTLn; try done; [|lia]. lia.
      + destruct (decide (keyv2 = lb)) as [->|NEQkeyv2]; [done|]. simpl.
        iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact Eqgenl2|].
        iDestruct "H" as (????????) "(EINFO & _ & [%EV _] & _ & _ & _ & _ & _ & CASE & _)".
        iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-.
        rewrite eVl2EV in EV. inversion EV. subst node' tval Vm. clear EV.
        iEval (rewrite decide_False; [|lia]) in "CASE". iDestruct "CASE" as (?) "[ICE %LeVVl2]".
        iDestruct "ICEkeyv2" as (?) "ICEkeyv2".
        iDestruct (IsCE_agree with "ICEkeyv2 ICE") as %->.
        repeat iExists _. iFrame "ICEkeyv2". iPureIntro. solve_lat.
    - repeat iExists _. iFrame "eln2✓eVln2". rewrite last_snoc eVln2EV.
      iSplit; [done|]. iFrame "np↪γp". }

  iMod ("Hclose" with "[HkN2 HLP2' Hγr2 Hγp2 Hγkn2 Hnodes2 Hγgn2]") as "_".
  { iNext. repeat iExists _. iFrame "Hγg Hγr2 Hγp2 Hγkn2 HkN2 Hnodes2 HLP2' HLnode2' Hγgn2 TNG2".
    iPureIntro. split_and!; try done; [set_solver +SubLPN2NG2 SubLPN2'LPN2|].
    rewrite lookup_app_l; last first.
    { rewrite take_length. apply lookup_lt_Some in LP2idxnp. lia. }
    rewrite lookup_take_Some. split; try done. lia. }

  iModIntro. wp_pures. rewrite !shift_0. wp_read. wp_write.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_write.
  wp_pures. rewrite -[Z.to_nat 3]/(3%nat). wp_read. wp_let.

  wp_apply (wp_delete _ _ _ _ [ #np; #nf; #np'; #(bool_decide (keyv1 = keyv))]%V
    with "[lic↦ lic₁↦ lic₂↦ lic₃↦ †lic]"); [solve_ndisj|simpl;lia|..].
  { iSplitR "†lic"; [|iLeft; iFrame "†lic"].
    rewrite !own_loc_na_vec_cons !shift_lblock_assoc own_loc_na_vec_nil. iFrame. }
  iIntros "_". wp_pures.

  iDestruct "Post" as (????????) "(H1 & H2 & H3 & H4 & % & CASE)".

  destruct (decide (keyv1 = keyv)) as [->|NEQkeyv1].
  - rewrite bool_decide_true; [|done]. iApply ("HΦ" $! (Some dval1)).
    simpl. iFrame "⊒V1 lc↦ lc₁↦ H1 H2 H3 H4". iSplit; last iSplit.
    { repeat iExists _. iFrame "Hγg HInv Tl Iγh HMl₁ ⊒Mh0@V0' ⊒M@V0' keyv↪γ". iSplitL; [|done].
      iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. solve_lat. }
    { iPureIntro. rewrite decide_True in H; [|lia].
      des. split_and!; try done. clear -LeV0V0' LeV0'Vl1V1. solve_lat. }
    iEval (rewrite decide_True; [|lia]) in "CASE". iFrame "CASE".
  - rewrite bool_decide_false; [|lia]. iApply ("HΦ" $! None).
    simpl. iFrame "⊒V1 lc↦ lc₁↦ H1 H2 H3 H4". iSplit; last iSplit.
    { repeat iExists _. iFrame "Hγg HInv Tl Iγh HMl₁ ⊒Mh0@V0' ⊒M@V0' keyv↪γ". iSplitL; [|done].
      iApply view_at_unfold. rewrite monPred_at_in. iPureIntro. solve_lat. }
    { iPureIntro. rewrite decide_False in H; [|lia].
      des. split_and!; try done. clear -LeV0V0' LeV0'Vl1V1. solve_lat. }
    iEval (rewrite decide_False; [|lia]) in "CASE". iFrame "CASE".
Qed.

End Harris_find.
