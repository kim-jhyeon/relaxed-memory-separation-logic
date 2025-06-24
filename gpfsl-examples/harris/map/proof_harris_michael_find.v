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

Section Harris_michael_find.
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

Definition HMLoopInv γr γgn γk γko γh p M eh l lic lb keyv : vProp :=
  ∃ np nf np' pidx,
    HLoopInvInternal p pidx γr γgn γk γko γh M eh l lb keyv np nf np' ∗
    lic ↦ #np ∗ (lic >> 1) ↦ #nf.

Lemma harris_michael_find_spec :
  harris_find_spec_strong' harris_michael_find.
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
  iDestruct "lic↦" as "(lic↦ & lic₁↦ & lic₂↦ & _)".
  wp_read. wp_write. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_write.

  iAssert (∃ γnl, NodeTracked' γr γgn γnl nl ∗ LinkPointsTo γr (Link γh eh) γnl)%I with "[-]" as "#eh↦ₗγnl".
  { iDestruct "LInv" as (????????) "(PATH✓ & %Hp & #lip✓eVlp & #lif✓eVlf & #Tnp & (%γnf & #Tnf & #lif↦ₗγnf) &
    (%Lnpidx & %Ltzpkeyv & %Hpidx & %eVlpEV & %LASTp & %eVlfEV) & [%Ln0 %EQLn] & #Ln✓ & %INCLLn & #HMLn & #LDLn)".
    inversion LASTp. subst lif. iExists _. iFrame "Tnf lif↦ₗγnf". }

  iAssert (∃ p, HMLoopInv γr γgn γk γko γh p M eh l lic lb keyv)%I with "[LInv lic↦ lic₁↦]" as (p) "LInv".
  { iExists _. repeat iExists _. iFrame "LInv lic↦ lic₁↦ lic₂↦". }

  wp_bind (harris_michael_find_inner _)%E.
  iCombine "LInv ⊒Mh0 ⊒Vkl ⊒M" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0") as (V0')
    "(#⊒V0' & %LeV0V0' & (LInv@V0' & #⊒Mh0@V0' & #⊒Vkl@V0' & #⊒M@V0'))".
  iDestruct (view_at_unfold with "⊒Vkl@V0'") as "⊒Vkl@V0''".
  rewrite monPred_at_in. iDestruct "⊒Vkl@V0''" as %LeVklV0'. iClear "⊒Vkl@V0'".
  iLöb as "IH2" forall (p V0' LeV0V0' LeVklV0') "⊒V0' ⊒Mh0@V0' ⊒M@V0'". (* Inner Löb induction *)

  iDestruct "LInv@V0'" as (????) "(H & lic↦ & lic₁↦)".
  iDestruct "H" as (????????) "(PATH✓ & %Hp & #lip✓eVlp & #lif✓eVlf & #Tnp & (%γnf & #Tnf & #lif↦ₗγnf) &
    (%Lnpidx & %Ltzpkeyv & %Hpidx & %eVlpEV & %LASTp & %eVlfEV) & [%Ln0 %EQLn] & #Ln✓ & %INCLLn & #HMLn & #LDLn)".
  apply lookup_lt_Some in Hpidx as LTpidx. rewrite !view_at_objective_iff.

  iDestruct (view_at_elim with "⊒V0' lic₁↦") as "lic₁↦".
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read.
  wp_pures. rewrite shift_0. wp_bind (!ᵃᶜ_)%E.

  (* Inv access 1 *)
  iInv "HInv" as ">H" "Hclose".
  iDestruct "H" as (γkn1 γr1 γp1 γgn1 lb1 ub1 kN1 nodes1 LP1 LPN1) "(%NG1 & Hγg' & Hγr1 &
    Hγkn1 & Hγp1 & Hγgn1 & HkN1 & Hnodes1 & HLP1 & HLnode1 & #TNG1 & (%VALdom1 & %VALLP1 &
    %SubLPN1NG1 & %LPl1 & %LTlb1ub1))".
  iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
  subst γkn1 γr1 γp1 γgn1 lb1 ub1. clear EQgname. iClear "Hγg'".

  iDestruct (ReachableInv_NodeTracked' with "Hγr1 Tnf") as %INnfnodes1.
  iDestruct (big_sepS_delete with "Hnodes1") as "[H Hnodes1]"; [exact INnfnodes1|].
  iDestruct "H" as (γl1 γls1 El1 omol1 mol1 keyv1 dval1 Vb1 Vk1 genk1 γw1)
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

      iApply (harris_find_post_get V0' _ 0 with "[PATH✓] ⊒V1 ⊒M ⊒Mh0 [] keyv↪γ Hγr1 HkN1 Hnodes1 []
        Hγw1◯ Tnf el1✓eVl1 M⊢Mnf [] HMl1 HMl1₁ RESl1 [] HMl₁").
      { solve_lat. } { rewrite eVl1EV. done. } { solve_lat. } { rewrite decide_False; [|lia]. done. }
      { lia. } { lia. } { done. } { by rewrite Hwr. } { lia. }
      + iExists lip,lif,eVlp,eVlf,tvalp,tvalf. iExists Ln,zp. iFrame "PATH✓ lip✓eVlp lif✓eVlf Tnp Ln✓ HMLn LDLn".
        iSplit; [done|]. iSplit. { iExists _. iFrame "Tnf lif↦ₗγnf". done. } iPureIntro. split_and!; try done.
      + iExists _. iFrame "⊒Mnf'@V1".
        iApply view_at_objective_iff. iApply big_sepS_singleton.
        iDestruct (big_sepS_elem_of _ _ 0 with "COND_iMnf") as "H"; [set_solver|].
        iDestruct "H" as (?) "[EQ %IN]". iExists _. iFrame "EQ". iPureIntro. set_solver +IN.
      + rewrite decide_False; [|lia]. iExists _. iFrame "el1✓eVl1". iPureIntro. rewrite eVl1EV. done.
      + iApply big_sepS_forall. iIntros (e eMnf).
        iDestruct (big_sepS_elem_of with "COND_iMnf") as "H"; [exact eMnf|].
        iDestruct "H" as (e') "[e=e' %e'iMnf]".
        iDestruct (big_sepS_elem_of with "UBl1") as "e'≤e0"; [exact e'iMnf|].
        iApply (OmoEq_Le_trans with "e=e' e'≤e0").
      + iExists _. iFrame "⊒Mnf'@V1". iApply view_at_objective_iff. iApply big_sepS_singleton.
        iDestruct (big_sepS_elem_of _ _ 0 with "COND_iMnf") as "H"; [set_solver|].
        iDestruct "H" as (?) "[EQ %IN]". iExists _. iFrame "EQ". iPureIntro. set_solver +IN.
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
      iApply (harris_find_post_get V0' _ genl1 with "[PATH✓] ⊒V1 ⊒M ⊒Mh0 [] keyv↪γ Hγr1 HkN1 Hnodes1 []
        Hγw1◯ Tnf el1✓eVl1 M⊢Mnf [] HMl1 HMl1₁ RESl1 [] HMl₁").
      { solve_lat. } { by rewrite eVl1EV. } { solve_lat. } { destruct (decide (keyv1 = keyv)); [|done]. solve_lat. }
        { lia. } { lia. } { done. } { done. } { lia. }
      + iExists lip,lif,eVlp,eVlf,tvalp,tvalf. iExists Ln,zp. iFrame "PATH✓ lip✓eVlp lif✓eVlf Tnp Ln✓ HMLn LDLn".
        iSplit; [done|]. iSplit. { iExists _. iFrame "Tnf lif↦ₗγnf". done. } iPureIntro. split_and!; try done.
      + iExists _. iFrame "⊒Mnf'@V1".
        iApply view_at_objective_iff. iApply big_sepS_singleton.
        iDestruct (big_sepS_elem_of _ _ 0 with "COND_iMnf") as "H"; [set_solver|].
        iDestruct "H" as (?) "[EQ %IN]". iExists _. iFrame "EQ". iPureIntro. set_solver +IN.
      + rewrite decide_True; [|lia]. iFrame "Linkl1".
      + iApply big_sepS_forall. iIntros (e eMnf).
        iDestruct (big_sepS_elem_of with "COND_iMnf") as "H"; [exact eMnf|].
        iDestruct "H" as (e') "[e=e' %e'iMnf]".
        iDestruct (big_sepS_elem_of with "UBl1") as "e'≤e0"; [exact e'iMnf|].
        iApply (OmoEq_Le_trans with "e=e' e'≤e0").
      + iExists _. iFrame "⊒Mnf'@V1". iApply view_at_objective_iff. iApply big_sepS_singleton.
        iExists _. iFrame "el1=eln1". iPureIntro. set_solver-. }

  (* Close the invariant *)
  iMod ("Hclose" with "[Hγr1 Hγkn1 Hγp1 HkN1 HLP1 HLnode1 Hnodes1 Hγgn1]") as "_".
  { repeat iExists _. iFrame "∗#%". done. }

  iDestruct (view_at_elim with "⊒V0' lic↦") as "lic↦".
  iModIntro. wp_pures. destruct (decide (tval = 0%Z)) as [->|NEQtval0]; last first.
  { (* Read tagged pointer. Try physical deletion *)
    iDestruct (view_at_elim with "⊒V0' PATH✓") as "PATH✓".
    iDestruct "CASE" as "[[[-> _] _]|[%NEQkeyv1ub [[-> %LTkeyv1keyv]|->]]]"; [done..|].
    rewrite (bool_decide_false (1%Z = 0%Z)); [|done]. wp_pures.
    rewrite shift_0. wp_read. wp_bind (casʳᵉˡ(_,_,_))%E.

    iEval (rewrite decide_True; [|lia]) in "Linkl1".
    iDestruct (big_sepL_lookup with "Linkl1") as "H"; [exact Eqgenl1|].
    iDestruct "H" as (????????) "(EINFO & _ & [%EV _] & _ & HMnode'₁ & Tnode' &
      el1↦ₗγl' & [%LeVk'Vl1 %LTkeyv1keyv'] & _)".
    iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
    rewrite eVl1EV in EV. inversion EV. subst oloc tval Vm. clear EV.

    (* Inv access 2 *)
    iInv "HInv" as ">H" "Hclose".
    iDestruct "H" as (γkn2 γr2 γp2 γgn2 lb2 ub2 kN2 nodes2 LP2 LPN2) "(%NG2 & Hγg' & Hγr2 &
      Hγkn2 & Hγp2 & Hγgn2 & HkN2 & Hnodes2 & HLP2 & HLnode2 & #TNG2 & (%VALdom2 & %VALLP2 &
      %SubLPN2NG2 & %LPl2 & %LTlb2ub2))".
    iCombine "Hγg Hγg'" gives %EQgname%to_agree_op_inv_L. inversion EQgname.
    subst γkn2 γr2 γp2 γgn2 lb2 ub2. clear EQgname. iClear "Hγg'".

    iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tnp") as %INnpnodes2.
    iDestruct (big_sepS_delete with "Hnodes2") as "[H Hnodes2]"; [exact INnpnodes2|].
    iDestruct "H" as (γl2 γls2 El2 omol2 mol2 keyv2 dval2 Vb2 Vk2 genk2 γw2)
      "(Ml2● & omol2↦ & #HMl2 & #HMl2₁ & %COND_dval2 & Hγw2 & #Tγl2 & RESl2 & Linkl2 & LastLinkl2)".
    iDestruct (NodeTracked'_agree_1 with "Tnp Tγl2") as %<-. iClear "Tγl2".
    iDestruct (OmoAuth_Linearizable with "Ml2●") as %OMO_GOODl2.
    iDestruct (OmoSnapOmo_get with "Ml2●") as "#Ml2◯".
    iDestruct (OmoAuth_omo_nonempty with "Ml2●") as %Nomol2.
    have NZomol2 : length omol2 ≠ 0 by destruct omol2.

    iAssert (∃ Mnp, SeenEdges lip.(node) Mnp)%I with "[PATH✓]" as (Mnp) "#⊒Mnp".
    { iDestruct "PATH✓" as "(_ & _ & H)". iClear "LDLn".
      have [lz Hlz] : is_Some (Ln !! pidx) by rewrite lookup_lt_is_Some; apply lookup_lt_Some in Hpidx; lia.
      rewrite big_sepL2_lookup; [|done|done].
      iDestruct "H" as (?) "(_ & #EINFO & #⊒Mnp & _)".
      iExists _. iFrame "⊒Mnp". }

    iDestruct "⊒Mnp" as (iMnp) "[⊒iMnp COND_iMnp]".
    wp_apply (append_only_loc_cas_only_cas _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∅
      with "[$Ml2● $omol2↦ $⊒iMnp $⊒V1]"); try done; [solve_ndisj|].
    iIntros (b2 el2 genl2 vl2 Vl2 V2 mol2' omol2' eVl2 eVln2)
      "(Pures & _ & #el2✓eVl2 & #eln2✓eVln2 & Ml2● & #⊒V2 & #⊒Mnp'@V2 & omol2↦ & CASE)".
    iDestruct "Pures" as %(Eqgenl2 & eVl2EV & LeV1V2).
    iDestruct "CASE" as "[(Pures & _) | [Pures Vw2]]".
    { (* Physical deletion failed, retry *)
      iDestruct "Pures" as %(-> & NEqvl2 & -> & Homol2 & eVln2EV & eVln2SYNC).
      iDestruct (big_sepS_delete_2 with "[Ml2● omol2↦ Hγw2 RESl2 Linkl2 LastLinkl2] Hnodes2") as "Hnodes2".
      { repeat iExists _. iFrame "Ml2● omol2↦ RESl2 HMl2 HMl2₁ Tnp".
        rewrite Homol2 omo_insert_r_write_op. iFrame "Hγw2 Linkl2 LastLinkl2". done. }

      iMod ("Hclose" with "[Hγr2 Hγkn2 Hγp2 HkN2 HLP2 HLnode2 Hnodes2 Hγgn2]") as "_";
        [by repeat iExists _; iFrame "∗#"|].
      iModIntro. wp_if. wp_if.

      wp_apply (wp_delete _ _ _ _ [ #np; #nf; #☠]%V
        with "[lic↦ lic₁↦ lic₂↦ †lic]"); [solve_ndisj|simpl;lia|..].
      { iSplitR "†lic"; [|iLeft; iFrame "†lic"].
        rewrite !own_loc_na_vec_cons !shift_lblock_assoc own_loc_na_vec_nil. iFrame. }
      iIntros "_". wp_seq.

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

    (* Physical deletion success, proceed to the next iteration *)
    iDestruct "Pures" as %(-> & -> & ->).
    iDestruct "Vw2" as (Vw2 (Eqmol2 & Homol2 & eVln2EV & eVln2SYNC &
      LeVl2Vw2 & NEqVl2Vw2 & NLeV2Vl2 & NEqV1V2 & LeV2Vw2)) "_".

    (* Prove that `keyv2 ≠ ub` *)
    destruct (decide (keyv2 = ub)) as [->|NEQkeyv2ub].
    { rewrite decide_False; [|lia].
      iDestruct "Linkl2" as (?) "[#EINFO [%Hwr %EV]]".
      rewrite omo_write_op_length !Hwr /= in Eqgenl2. inversion Eqgenl2. subst el2. clear Eqgenl2.
      iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
      rewrite eVl2EV in EV. inversion EV. }
    rewrite decide_True; [|lia]. iDestruct "Linkl2" as "#Linkl2".

    (* Prove that `np` is in the latest path *)
    iDestruct "LastLinkl2" as (????) "(#EINFO & [%LAST %EV] & np↪γp)".
    rewrite last_lookup' -omo_write_op_length Eqgenl2 in LAST. inversion LAST. subst elf. clear LAST.
    iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
    rewrite eVl2EV in EV. inversion EV. subst oloc tval. clear EV. simpl.
    iDestruct (ghost_map_lookup with "Hγp2 np↪γp") as %npLPN2.
    apply lookup_gset_to_gmap_Some in npLPN2 as [npLPN2%VALLP2 _].
    rewrite elem_of_list_lookup in npLPN2. destruct npLPN2 as [idxnp LP2idxnp].

    (* Prove that `nf` is the immediate successfor of `np` in the latest path *)
    iAssert (⌜ LP2 !! (S idxnp) = Some nf ⌝)%I with "[-]" as %LP2Sidxnp.
    { destruct (le_lt_dec (length LP2) (S idxnp)) as [LE|LT].
      { apply lookup_lt_Some in LP2idxnp as LTidxnp.
        iDestruct "HLnode2" as (??) "[HM %LAST]".
        rewrite last_lookup' (_: length LP2 - 1 = idxnp) in LAST; [|lia].
        rewrite LP2idxnp in LAST. inversion LAST. subst Lnode.
        iDestruct (meta_agree with "HMl2₁ HM") as %[[-> ->]%pair_inj _]%pair_inj. lia. }
      rewrite -lookup_lt_is_Some in LT. destruct LT as [n Hn].
      iDestruct (big_sepL_lookup with "HLP2") as "H"; [exact LP2idxnp|].
      iDestruct ("H" $! n with "[]") as "H". { rewrite (_: idxnp + 1 = S idxnp); [|lia]. done. }

      iDestruct "H" as (????????????) "(%&%&%&%& #Tnp' & #Tn & #EINFO & %EV & _ &
        #HMnp & Hγw2' & %LAST & _)".
      iDestruct (NodeTracked'_agree_2 with "Tnp Tnp'") as %<-. iClear "Tnp'".
      iDestruct (meta_agree with "HMl2 HMnp") as %[<- <-]%pair_inj. iClear "HMl2".
      iDestruct (mono_list_auth_own_agree with "Hγw2 Hγw2'") as %[_ <-].
      rewrite last_lookup' -omo_write_op_length Eqgenl2 in LAST.
      inversion LAST. subst elf. clear LAST.
      iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
      rewrite eVl2EV in EV. inversion EV. subst n tval. clear EV. done. }

    (* Prove that `node'` is the immediate successfor of `nf` in the latest path *)
    iDestruct (ReachableInv_NodeTracked' with "Hγr2 Tnf") as %nfnodes2.
    iAssert (⌜ LP2 !! (S (S idxnp)) = Some node' ⌝)%I with "[-]" as %LP2SSidxnp.
    { destruct (le_lt_dec (length LP2) (S (S idxnp))) as [LE|LT].
      { apply lookup_lt_Some in LP2Sidxnp as LTSidxnp.
        iDestruct "HLnode2" as (??) "[HM %LAST]".
        rewrite last_lookup' (_: length LP2 - 1 = S idxnp) in LAST; [|lia].
        rewrite LP2Sidxnp in LAST. inversion LAST. subst Lnode.
        iDestruct (meta_agree with "HMl1₁ HM") as %[[-> ->]%pair_inj _]%pair_inj. lia. }
      rewrite -lookup_lt_is_Some in LT. destruct LT as [n Hn].
      iDestruct (big_sepL_lookup with "HLP2") as "H"; [exact LP2Sidxnp|].
      iDestruct ("H" $! n with "[]") as "H";
        [rewrite (_: S (S idxnp) = S idxnp + 1) in Hn; [done|lia]|].
      iDestruct "H" as (????????????) "(%&%&%&%& #Tnf' & #Tn & #EINFO & %EV & _ &
        #HMnf & Hγwk2' & %LAST & _)".
      iDestruct (NodeTracked'_agree_2 with "Tnf Tnf'") as %<-. iClear "Tnf'".
      iDestruct (meta_agree with "HMl1 HMnf") as %[<- <-]%pair_inj. iClear "HMl1".

      destruct (decide (nf = np)) as [->|NEQnfnp].
      { iDestruct (meta_agree with "HMl1₁ HMl2₁") as %[[<- <-]%pair_inj <-]%pair_inj.
        iDestruct (big_sepL_lookup with "HMLn") as (??) "HM"; [exact Lnpidx|]. simpl.
        iDestruct (meta_agree with "HMl1₁ HM") as %[[<- <-]%pair_inj <-]%pair_inj.
        des. rewrite fmap_last last_lookup' -list_lookup_fmap list_lookup_fmap_Some in LTLASTLnkeyv1. des.
        have COND : pidx ≤ length Ln - 1 by lia.
        specialize (monotone_le _ _ _ _ _ INCLLn Lnpidx LTLASTLnkeyv1 COND) as LT. simpl in LT. lia. }
      destruct (decide (γnf = lip.(node))) as [->|NEQγnf].
      { by iDestruct (NodeTracked'_agree_1 with "Tnp Tnf") as %<-. }

      iDestruct (big_sepS_elem_of _ _ γnf with "Hnodes2") as "H"; [set_solver +nfnodes2 NEQγnf|].
      iDestruct "H" as (???????????) "(Ml● & _ & #HM & #HM₁ & _ & Hγwk2 & #Tnf' & _ & Link & _)".
      iDestruct (NodeTracked'_agree_1 with "Tnf Tnf'") as %<-. iClear "Tnf'".
      iDestruct (meta_agree with "HMnf HM") as %[<- <-]%pair_inj. iClear "HM".
      iDestruct (meta_agree with "HMl1₁ HM₁") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HM₁".
      iDestruct (mono_list_auth_own_agree with "Hγwk2 Hγwk2'") as %[_ <-].

      (* Prove that `el1` is still the last write event *)
      iDestruct (mono_list_idx_own_get with "Hγw1◯") as "IDX"; [exact Eqgenl1|].
      iDestruct (mono_list_auth_idx_lookup with "Hγwk2 IDX") as %Hgenl1.
      iDestruct (logical_deletion_last_message with "Hγwk2 Link el1✓eVl1") as %LASTomol.
      { rewrite elem_of_list_lookup. by eexists. } { rewrite eVl1EV. done. } { lia. }
      rewrite LAST in LASTomol. inversion LASTomol. subst elf.
      iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-.
      rewrite eVl1EV in EV. inversion EV. subst n tval. done. }

    (* Update an invariant for the latest path *)
    iDestruct (OmoLt_get_append_w _ _ _ _ _ _ (length El2) with "[Ml2●] el2✓eVl2") as "#el2<eln2".
    { rewrite -lookup_omo_wr_event in Eqgenl2. eapply lookup_omo_event_valid in Eqgenl2; [|done].
      unfold not. intros. subst el2. rewrite lookup_lt_is_Some in Eqgenl2. lia. }
    { rewrite Homol2. iFrame. }
    iPoseProof "Tnp" as "[Tnp' _]".
    iDestruct (ShadowedBy_overwrite with "Tnp' el2<eln2") as "#el2←eln2".
    iMod (physical_deletion_LP_update with "HkN2 HLP2 HLnode2 Hnodes2 Hγr2 Hγp2 Hγkn2 [] HMl2 HMl2₁ Hγw2
      Tnp Linkl2 el2←eln2 el2✓eVl2 eln2✓eVln2") as (LPN2' ????) "(HkN2 & HLP2' & #HLnode2' & Hnodes2 & Hγr2 &
      Hγp2 & Hγkn2 & Hγw2 & #Tnode'' & #eln2↦ₗγl' & #HMnode'₁' & #ICEkeyv2 & #BIG_ICE & [%VALLP2' %SubLPN2'LPN2])".
    { done. } { done. } { exact LP2SSidxnp. }  { lia. } { rewrite last_lookup' -omo_write_op_length. done. }
    { eexists. rewrite eVl2EV. done. } { rewrite eVln2EV. done. } { solve_lat. }
    { iApply big_sepL_forall. iIntros (idx n Hn).
      rewrite lookup_drop lookup_take_Some in Hn. destruct Hn as [Hn LTidx].
      have EQidx : idx = 0 by lia. subst idx. rewrite Nat.add_0_r LP2Sidxnp in Hn. inversion Hn. subst n.
      iDestruct (mono_list_lb_own_le (take (S genl1) (omo_write_op omol1)) with "Hγw1◯")
        as "Hγw1◯'"; [by apply prefix_take|].
      repeat iExists _. iFrame "Tnf HMl1 el1✓eVl1 Hγw1◯'". iPureIntro. rewrite eVl1EV.
      split_and!; try done; [|solve_lat].
      rewrite last_lookup' take_length Nat.min_l; [|by apply lookup_lt_Some in Eqgenl1; lia].
      rewrite (_: S genl1 - 1 = genl1); [|lia]. rewrite lookup_take; [done|lia]. }
    iDestruct (NodeTracked'_agree_2 with "Tnode' Tnode''") as %<-. iClear "Tnode''".
    iDestruct (meta_agree with "HMnode'₁ HMnode'₁'") as %[[<- <-]%pair_inj <-]%pair_inj. iClear "HMnode'₁'".
    iDestruct (mono_list_lb_own_get with "Hγw2") as "#Hγw2◯".

    (* Close the invariant *)
    iDestruct (big_sepS_delete_2 with "[Ml2● omol2↦ RESl2 Hγw2 np↪γp] Hnodes2") as "Hnodes2".
    { repeat iExists _. iFrame "Ml2● omol2↦ HMl2 HMl2₁ RESl2 Tnp".
      rewrite Homol2 omo_append_w_write_op. iFrame "Hγw2". iSplitR; [done|]. iSplitR.
      - rewrite decide_True; [|lia]. iApply big_sepL_snoc. iFrame "Linkl2".
        repeat iExists _. iFrame "eln2✓eVln2 HMnode'₁ Tnode' eln2↦ₗγl' BIG_ICE".
        iSplit; last iSplit. 2: iPureIntro; rewrite eVln2EV; split; [done|]; by left.
        { iApply (view_at_mono with "⊒Mnp'@V2"); [solve_lat|]. iApply OmoEview_mono; set_solver-. }

        rewrite {1}(_: length (omo_write_op omol2) = S (length (omo_write_op omol2) - 1));
          [|by rewrite -omo_write_op_length; lia]. iSplit; last iSplit.
        { rewrite -omo_write_op_length.
          iDestruct (mono_list_idx_own_get (length omol2 - 1)%nat with "Hγw2◯") as "IDX".
          { rewrite lookup_app_l; [done|]. by apply lookup_lt_Some in Eqgenl2. }
          repeat iExists _. iFrame "IDX el2✓eVl2". iPureIntro. rewrite eVl2EV. done. }
        { iDestruct (big_sepL_lookup with "HMLn") as (??) "HM₁"; [exact Lnpidx|].  simpl.
          iDestruct (meta_agree with "HMl2₁ HM₁") as %[[<- <-]%pair_inj <-]%pair_inj.
          iPureIntro. split; [solve_lat|]. des.
          rewrite last_lookup' list_lookup_fmap_Some in LTLASTLnkeyv1. des.
          rewrite fmap_length in LTLASTLnkeyv1.

          have COND : pidx ≤ length Ln - 1 by lia.
          specialize (monotone_le _ _ _ _ _ INCLLn Lnpidx LTLASTLnkeyv1 COND) as LT.
          simpl in *. lia. }
        destruct (decide (keyv2 = lb)); [done|]. simpl.

        iDestruct (big_sepL_lookup with "Linkl2") as "H"; [exact Eqgenl2|].
        iDestruct "H" as (????????) "(EINFO & _ & [%EV _] & _ & _ & _ & _ & _ & CASE & _)".
        iDestruct (OmoEinfo_agree with "el2✓eVl2 EINFO") as %<-. iClear "EINFO".
        rewrite eVl2EV in EV. inversion EV. subst node'0 tval Vm. clear EV.
        rewrite decide_False; [|lia]. iDestruct "CASE" as (?) "[ICE %LeVVl2]".
        iDestruct "ICEkeyv2" as (?) "ICEkeyv2".
        iDestruct (IsCE_agree with "ICEkeyv2 ICE") as %->.
        repeat iExists _. iFrame "ICEkeyv2". iPureIntro. solve_lat.
      - repeat iExists _. iFrame "eln2✓eVln2".
        rewrite last_snoc eVln2EV. iSplit; [done|]. iFrame "np↪γp". }

    iMod ("Hclose" with "[Hγr2 Hγp2 Hγkn2 HkN2 Hnodes2 HLP2' HLnode2' Hγgn2]") as "_".
    { iNext. repeat iExists _. iFrame "Hγg Hγr2 Hγp2 Hγkn2 HkN2 Hnodes2 HLP2' HLnode2' Hγgn2 TNG2".
      iPureIntro. split_and!; try done. { set_solver +SubLPN2NG2 SubLPN2'LPN2. }
      rewrite lookup_app_l; last first.
      { rewrite take_length. apply lookup_lt_Some in LP2idxnp. lia. }
      rewrite lookup_take_Some. split; try done. lia. }

    iModIntro. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.

    set nlif := Link γnf el1.
    set p' := p ++ [nlif].
    set Ln' := Ln ++ [(nf, keyv1)].
    iAssert (HMLoopInv γr γgn γk γko γh p' M eh l lic lb keyv)%I with "[lic↦ lic₁↦ M⊢Mnf PATH✓]" as "LInv".
    { do 3 iExists _. iExists pidx. iFrame "lic↦ lic₁↦".
      iExists lip,nlif,eVlp,eVl1,tvalp,1%Z,Ln',zp. iFrame "Tnp lip✓eVlp el1✓eVl1". iSplitL.
      { iDestruct "PATH✓" as "(#H1 & #H2 & #H3)". iSplitL; last iSplitL.
        - iApply (PathConsistency_snoc with "H1 []"); [done|]. iFrame "lif↦ₗγnf".
        - iApply big_sepL_snoc. iFrame "H2". iExists _. iFrame "M⊢Mnf".
          iApply big_sepS_forall. iIntros (e eMnf).
          iDestruct (big_sepS_elem_of with "COND_iMnf") as "H"; [exact eMnf|].
          iDestruct "H" as (e') "[e=e' %e'iMnf]".
          iDestruct (big_sepS_elem_of with "UBl1") as "e'≤el1"; [exact e'iMnf|].
          iApply (OmoEq_Le_trans with "e=e' e'≤el1").
        - iApply big_sepL2_snoc. iFrame "H3".
          repeat iExists _. iFrame "el1✓eVl1". simpl. iSplit; last iSplit.
          + repeat iExists _. iFrame "Tnf HMl1 Hγw1◯". iPureIntro. rewrite elem_of_list_lookup. by eexists.
          + iDestruct (big_sepL_lookup with "Linkl1") as "H"; [exact Eqgenl1|].
            iDestruct "H" as (????????) "(EINFO & ⊒el1@Vl1 & [%EV _] & _)".
            iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
            rewrite eVl1EV in EV. inversion EV. subst node'0 tval Vm. clear EV.
            iDestruct (view_at_mono_2 _ V1 with "⊒el1@Vl1") as "⊒el1@V1"; [solve_lat|].
            iDestruct (view_at_elim with "⊒V1 ⊒el1@V1") as "⊒el1".
            iExists _. iFrame "⊒el1". iApply big_sepS_singleton.
            iExists el1. iSplitL; [|iPureIntro; set_solver-].
            iApply (OmoEq_get_from_Einfo with "el1✓eVl1").
          + rewrite eVl1EV /=. iApply monPred_in_mono; [|iFrame "⊒V2"]. simpl. solve_lat. }
      iSplit. { iPureIntro. rewrite lookup_app_l; [done|]. lia. }
      iSplit. { iExists _. iFrame "Tnode' el1↦ₗγl'". }
      iSplit; last iSplit; last iSplit; last iSplit; last iSplit.
      - iPureIntro. rewrite last_snoc eVlpEV eVl1EV.
        split_and!; try done; (rewrite lookup_app_l; [done|lia]).
      - iPureIntro. rewrite !app_length /=. split; [|lia]. rewrite lookup_app_l; [done|lia].
      - iIntros (?????). des. apply lookup_lt_Some in H1 as LTi. rewrite app_length -EQLn /= in LTi.
        destruct (decide (i = length p - 1)) as [->|NEQi].
        + rewrite !lookup_app_l in H, H0; try lia. rewrite -last_lookup' LASTp in H. inversion H. subst li. clear H.
          rewrite Nat.sub_add in H1; [|lia]. rewrite EQLn lookup_app_1_eq in H1. inversion H1. subst lz'. clear H1.
          iExists _,_. iFrame "lif✓eVlf". iPureIntro. rewrite eVlfEV. done.
        + iApply ("Ln✓" $! i li lz lz'). iPureIntro.
          rewrite !lookup_app_l in H, H0, H1; try lia. split_and!; try done.
      - iIntros (i lz lz' Hi HSi). apply lookup_lt_Some in HSi as LTi. rewrite app_length /= in LTi.
        destruct (decide (i = length Ln - 1)) as [->|NEQi].
        + rewrite Nat.sub_add in HSi; [|lia]. rewrite lookup_app_1_eq in HSi. inversion HSi. subst lz'. clear HSi.
          rewrite lookup_app_l in Hi; [|lia].
          des. rewrite fmap_last last_lookup' Hi in LTLASTLnkeyv1. inversion LTLASTLnkeyv1. subst zf. clear LTLASTLnkeyv1.
          iPureIntro. simpl. lia.
        + iPureIntro. rewrite !lookup_app_l in Hi HSi; try lia. eapply INCLLn; try done.
      - iApply big_sepL_snoc. iFrame "HMLn". iExists _,_. iFrame "HMl1₁".
      - rewrite drop_app_le; [|lia]. rewrite drop_app_le; [|lia]. iApply big_sepL2_snoc. iFrame "LDLn".
        repeat iExists _. iFrame "el1✓eVl1". rewrite eVl1EV /=. iSplit; [|done].
        repeat iExists _. iFrame "Tnf HMl1 Hγw1◯". iPureIntro. rewrite elem_of_list_lookup. by eexists. }

    iDestruct (view_at_intro_incl with "LInv ⊒V2") as (V2') "(#⊒V2' & %LeV2V2' & LInv@V2')".
    iDestruct (view_at_mono_2 _ V2' with "⊒Mh0@V0'") as "⊒Mh0@V2'"; [solve_lat|].
    iDestruct (view_at_mono_2 _ V2' with "⊒M@V0'") as "⊒M@V2'"; [solve_lat|].
    iApply ("IH2" $! p' V2' with "[] [] lc↦ lc₁↦ HΦ †lic lic₂↦ LInv@V2' ⊒V2' ⊒Mh0@V2' ⊒M@V2'");
    iPureIntro; solve_lat. }

  iDestruct (view_at_mono_2 _ V1 with "RESl1") as "RESl1"; [solve_lat|].
  iDestruct (view_at_elim with "⊒V1 RESl1") as "(_ & _ & [% nf₁↦] & _)".
  simpl. wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_pures.

  have [LTkeyv1keyv|LEkeyvkeyv1] : (keyv1 < keyv ∨ keyv ≤ keyv1)%Z by lia.
  { (* No tag, node value is less than our goal. Proceed to next iteration *)
    iDestruct "CASE" as "[[[_ %LE] _]|[%NEQkeyv1ub [_|%Contra]]]"; try lia.
    rewrite (bool_decide_true (keyv1 < keyv)%Z); [|lia].
    wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.
    wp_pures. rewrite !shift_0. wp_write.

    rewrite decide_True; [|lia].
    iDestruct (big_sepL_lookup with "Linkl1") as "H"; [exact Eqgenl1|].
    iDestruct "H" as (????????) "(EINFO & ⊒el1@Vl1 & [%EV _] & _ & HMnode'₁ & Tnode' &
      el1↦ₗγl' & [%LeVk'Vl1 %LTkeyv1keyv'] & _)".
    iDestruct (OmoEinfo_agree with "el1✓eVl1 EINFO") as %<-. iClear "EINFO".
    rewrite eVl1EV in EV. inversion EV. subst oloc tval Vm. clear EV.

    set p' := p ++ [Link γnf el1].
    set Ln' := Ln ++ [(nf, keyv1)].
    iAssert (HMLoopInv γr γgn γk γko γh p' M eh l lic lb keyv)%I with "[lic↦ lic₁↦ M⊢Mnf PATH✓]" as "LInv".
    { do 3 iExists _. iExists (length p). iFrame "lic↦ lic₁↦".

      iExists (Link γnf el1),(Link γnf el1),eVl1,eVl1,0%Z,0%Z,Ln',keyv1. iSplitL.
      { iDestruct (view_at_elim with "⊒V0' PATH✓") as "PATH✓".
        iDestruct "PATH✓" as "(#H1 & #H2 & #H3)". iSplitL; last iSplitL.
        - iApply (PathConsistency_snoc with "H1 []"); [done|]. iFrame "lif↦ₗγnf".
        - iApply big_sepL_snoc. iFrame "H2". iExists _. iFrame "M⊢Mnf".
          iApply big_sepS_forall. iIntros (e eMnf).
          iDestruct (big_sepS_elem_of with "COND_iMnf") as "H"; [exact eMnf|].
          iDestruct "H" as (e') "[e=e' %e'iMnf]".
          iDestruct (big_sepS_elem_of with "UBl1") as "e'≤el1"; [exact e'iMnf|].
          iApply (OmoEq_Le_trans with "e=e' e'≤el1").
        - iApply big_sepL2_snoc. iFrame "H3". repeat iExists _.
          iFrame "el1✓eVl1". simpl. iSplit; last iSplit.
          + repeat iExists _. iFrame "Tnf HMl1 Hγw1◯". iPureIntro. rewrite elem_of_list_lookup. by eexists.
          + iDestruct (view_at_mono_2 _ V1 with "⊒el1@Vl1") as "⊒el1@V1"; [solve_lat|].
            iDestruct (view_at_elim with "⊒V1 ⊒el1@V1") as "⊒el1".
            iExists _. iFrame "⊒el1". iApply big_sepS_singleton.
            iExists el1. iSplitL; [|iPureIntro; set_solver-].
            iApply (OmoEq_get_from_Einfo with "el1✓eVl1").
          + rewrite eVl1EV /=. iApply monPred_in_mono; [|iFrame "⊒V1"]. simpl. solve_lat. }
      iFrame "Tnf el1✓eVl1". iSplit. { iPureIntro. rewrite lookup_app_l; [done|]. lia. }
      iSplit. { iExists _. iFrame "Tnode' el1↦ₗγl'". }
      iSplit; last iSplit; last iSplit; last iSplit; last iSplit.
      - iPureIntro. rewrite last_snoc lookup_app_1_eq EQLn lookup_app_1_eq eVl1EV. split_and!; try done.
      - iPureIntro. rewrite !app_length /=. split; [|lia]. rewrite lookup_app_l; [done|lia].
      - iIntros (?????). des. apply lookup_lt_Some in H1 as LTi. rewrite app_length -EQLn /= in LTi.
        destruct (decide (i = length p - 1)) as [->|NEQi].
        + rewrite !lookup_app_l in H, H0; try lia. rewrite -last_lookup' LASTp in H. inversion H. subst li. clear H.
          rewrite Nat.sub_add in H1; [|lia]. rewrite EQLn lookup_app_1_eq in H1. inversion H1. subst lz'. clear H1.
          iExists _,_. iFrame "lif✓eVlf". iPureIntro. rewrite eVlfEV. done.
        + iApply ("Ln✓" $! i li lz lz'). iPureIntro.
          rewrite !lookup_app_l in H, H0, H1; try lia. split_and!; try done.
      - iIntros (i lz lz' Hi HSi). apply lookup_lt_Some in HSi as LTi. rewrite app_length /= in LTi.
        destruct (decide (i = length Ln - 1)) as [->|NEQi].
        + rewrite Nat.sub_add in HSi; [|lia]. rewrite lookup_app_1_eq in HSi. inversion HSi. subst lz'. clear HSi.
          rewrite lookup_app_l in Hi; [|lia].
          des. rewrite fmap_last last_lookup' Hi in LTLASTLnkeyv1. inversion LTLASTLnkeyv1. subst zf. clear LTLASTLnkeyv1.
          iPureIntro. simpl. lia.
        + iPureIntro. rewrite !lookup_app_l in Hi HSi; try lia. eapply INCLLn; try done.
      - iApply big_sepL_snoc. iFrame "HMLn". iExists _,_. iFrame "HMl1₁".
      - iClear "∗#". do 2 (rewrite drop_ge; [|rewrite app_length /=;lia]). by iApply big_sepL2_nil. }

    iDestruct (view_at_intro_incl with "LInv ⊒V1") as (V1') "(#⊒V1' & %LeV1V1' & LInv@V1')".
    iDestruct (view_at_mono_2 _ V1' with "⊒Mh0@V0'") as "⊒Mh0@V1'"; [solve_lat|].
    iDestruct (view_at_mono_2 _ V1' with "⊒M@V0'") as "⊒M@V1'"; [solve_lat|].
    iApply ("IH2" $! p' V1' with "[] [] lc↦ lc₁↦ HΦ †lic lic₂↦ LInv@V1' ⊒V1' ⊒Mh0@V1' ⊒M@V1'");
    iPureIntro; solve_lat. }

  (* No tag, node value is not less than our goal. Stop iteration here. *)
  iDestruct "CASE" as "[[_ Post]|[_ [[_ %Contra]|%Contra]]]"; try lia. iClear "IH1 IH2".
  rewrite (bool_decide_false (keyv1 < keyv)%Z); [|lia].
  wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_write.
  wp_pures. rewrite !shift_0. wp_read. wp_write.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read. wp_write.
  wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_read. wp_let.

  wp_apply (wp_delete _ _ _ _ [ #np; #nf; #(bool_decide (keyv1 = keyv))]%V
    with "[lic↦ lic₁↦ lic₂↦ †lic]"); [solve_ndisj|simpl;lia|..].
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

End Harris_michael_find.
