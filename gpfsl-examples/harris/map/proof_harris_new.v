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

Section Harris_new.
Context `{!noprolG Σ, !atomicG Σ, !harrisG Σ}.

Local Notation iProp := (iProp Σ).
Local Notation vProp := (vProp Σ).

Record alloc_info :=
  mkAInfo {
    ai_key : Z;
    ai_γk : gname;
    ai_γks : gname;
    ai_γko : gname;
    ai_γkg : gname;
    ai_γgl : gname;
  }.

Implicit Types
  (γg γk γs γks γkn γr γl γls γkg γgl γp γw γa γgn γko : gname) (lb ub keyv : Z) (l node : loc)
  (nodes : gset gname)
  (kM : gmap Z (gname * eView))
  (kN : gmap Z (gname * gname * gname * gname)) (LP : list loc) (LPN : gset loc)
  (E : history harris_event) (El : history loc_event) (eVl : omo_event loc_event)
  (GL : list (gname * per_key_state))
  (OL : list alloc_info)
  (NG : gmap loc gname).

Local Open Scope nat_scope.

Lemma harris_new_spec :
  harris_new_spec' code_harris_operations.harris_new Key SeenKey.
Proof.
  intros N tid lb ub V0 LTlbub. iIntros (Φ) "#⊒V0 HΦ".
  wp_lam. wp_apply wp_new; [done|lia|done|].
  iIntros (lh) "([†lh|%] & lh↦ & HMlh & HMlh₁ & _)"; [|lia].
  wp_let. wp_apply wp_new; [done|lia|done|].
  iIntros (lt) "([†lt|%] & lt↦ & HMlt & HMlt₁ & _)"; [|lia].

  rewrite !own_loc_na_vec_cons !shift_0 !shift_lblock_assoc /=.
  iDestruct "lh↦" as "(lh↦ & lh₁↦ & lh₂↦ & _)".
  iDestruct "lt↦" as "(lt↦ & lt₁↦ & lt₂↦ & _)".
  wp_pures. rewrite shift_0. wp_write.
  wp_pures. rewrite shift_0. wp_write.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.
  wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_write.
  wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_apply wp_fupd. wp_write.

  iAssert (⌜ lh ≠ lt ⌝)%I with "[-]" as %NEQlhlt.
  { iIntros (?). subst lt.
    iDestruct (own_loc_na_combine with "lh↦ lt↦") as "H".
    iDestruct (own_loc_na_frac_1 with "H") as %?. done. }

  iCombine "lh↦ lh₁↦ lh₂↦ lt↦ lt₁↦ lt₂↦" as "RES".
  iDestruct (view_at_intro_incl with "RES ⊒V0") as (V1) "(#⊒V1 & %LeV0V1 & (lh↦ & lh₁↦ & lh₂↦ & lt↦ & lt₁↦ & lt₂↦))".

  iAssert (|==> @{V1} (∃ γlh γlsh V1h (eVlh : omo_event loc_event), ⊒V1h ∗
    OmoAuth γlh γlsh (1/2)%Qp [eVlh] (omo_append_w [] 0 []) [(0, (#lt, V1h))] _ ∗ @{V1h} OmoEview γlh {[0]} ∗
    append_only_loc lh γlh ∅ cas_only ∗ OmoEinfo γlh 0 eVlh ∗ ⌜ eVlh.(type) = WriteE (#lt, V1h) ∧ V1 ⊑ V1h ⌝))%I
      with "[lh↦]" as ">(%γlh & %γlsh & %V1h & %eVlh & #⊒V1h@V1 & Mlh● & #⊒Mlh@V1 & omolh↦ & #elh✓eVlh & [%eVlhEV %LeV1V1h])".
  { iAssert (@{V1} ⊒V1)%I with "[]" as "#⊒V1@V1"; [done|].
    iCombine "lh↦ ⊒V1@V1" as "RES". rewrite -view_at_bupd.
    iApply (view_at_mono with "RES"); [done|]. iIntros "[lh↦ #⊒V1]".
    iMod (append_only_loc_cas_only_from_na_rel with "⊒V1 lh↦") as (γlh γlsh V1h eVlh)
      "(#⊒V1h & Mlh● & [#⊒Mlh@V1h #⊒V1@V1h] & omolh↦ & _ & #elh✓eVlh & [%eVlhEV _])"; [done|].
    iModIntro. repeat iExists _. iFrame "∗#".
    iDestruct (view_at_unfold with "⊒V1@V1h") as "⊒V1@V1h'". rewrite monPred_at_in. iDestruct "⊒V1@V1h'" as %?.
    iPureIntro. done. }

  iAssert (|==> @{V1} (∃ γlt γlst V1t (eVlt : omo_event loc_event), ⌜ γlt ≠ γlh ⌝ ∗ ⊒V1t ∗
    OmoAuth γlt γlst (1/2)%Qp [eVlt] (omo_append_w [] 0 []) [(0, (#null, V1t))] _ ∗ @{V1t} OmoEview γlt {[0]} ∗
    append_only_loc lt γlt ∅ cas_only ∗ OmoEinfo γlt 0 eVlt ∗ ⌜ eVlt.(type) = WriteE (#null, V1t) ∧ V1 ⊑ V1t ⌝))%I
      with "[lt↦]" as ">(%γlt & %γlst & %V1t & %eVlt & %NEQγltγlh & #⊒V1t@V1 & Mlt● & #⊒Mlt@V1 & omolt↦ & #elt✓eVlt & [%eVltEV %LeV1V1t])".
  { iAssert (@{V1} ⊒V1)%I with "[]" as "#⊒V1@V1"; [done|].
    iCombine "lt↦ ⊒V1@V1" as "RES". rewrite -view_at_bupd.
    iApply (view_at_mono with "RES"); [done|]. iIntros "[lt↦ #⊒V1]".
    iMod (append_only_loc_cas_only_from_na_rel_cofinite {[γlh]} with "⊒V1 lt↦") as (γlt γlst V1t eVlt)
      "(%NIN & #⊒V1t & Mlt● & [#⊒Mlt@V1t #⊒V1@V1t] & omolt↦ & _ & #elt✓eVlt & [%eVltEV _])"; [done|].
    iModIntro. repeat iExists _. iFrame "∗#".
    iDestruct (view_at_unfold with "⊒V1@V1t") as "⊒V1@V1t'". rewrite monPred_at_in. iDestruct "⊒V1@V1t'" as %?.
    iPureIntro. split_and!; try done. set_solver. }

  iAssert (⌜ V1h = V1 ∧ V1t = V1 ⌝)%I with "[]" as %[-> ->].
  { rewrite !view_at_unfold !monPred_at_in. iDestruct "⊒V1h@V1" as %?. iDestruct "⊒V1t@V1" as %?.
    iPureIntro. solve_lat. }
  iClear "⊒V1h@V1 ⊒V1t@V1". clear LeV1V1h LeV1V1t. rewrite !view_at_objective_iff.

  (* Allocate resource for reachability analysis *)
  iMod (ReachableInv_alloc lh γlh) as (γr) "(Hγr & #Iγh & #Tlh' & #OPlh)".
  iAssert (@{V1} NodeInit γr γlh)%I with "[-]" as "#NINIT_γlh@V1".
  { iDestruct (view_at_objective_iff _ V1 with "Iγh") as "RES".
    iApply (view_at_mono with "RES"); [done|]. iApply InitNode_NodeInit. }
  iMod (new_link_to_new_node' γlt lt with "Hγr elh✓eVlh [$NINIT_γlh@V1]")
    as "(Hγr & #Tlt' & #NINIT_γlt@V1 & PBlt & #elh↦ₗγlt)".
  { set_solver. } { rewrite eVlhEV. done. }
  { iExists _. iFrame "⊒Mlh@V1". iApply view_at_objective_iff.
    iApply big_sepS_singleton. iExists 0. iSplitL; [|iPureIntro; set_solver-].
    iApply (OmoEq_get_from_Einfo with "elh✓eVlh"). }

  (* Allocate per-key OmoAuth *)
  set eVop := mkOmoEvent Init V1 {[0]}.
  set Ek := [eVop].
  set omok := omo_append_w [] 0 [].
  set stlistk : list per_key_state := [(None, V1)].
  set links := [Link γlh 0].

  iAssert (|==> ∃ OL, ⌜ ai_key <$> OL = Zseq lb (ub - 1) ⌝ ∗
    [∗ list] gen↦x ∈ OL,
      let GL : list (gname * per_key_state) := [(x.(ai_γgl), (None, V1))] in
      (⌜ x.(ai_key) = (lb + gen)%Z  ⌝ ∗
      @{V1} OmoEview x.(ai_γk) {[0]} ∗ OpEdge γr x.(ai_γk) x.(ai_γko) 0 (Link γlh 0) ∗
        ⎡mono_list_lb_own x.(ai_γkg) GL⎤ ∗ ⎡mono_list_lb_own x.(ai_γgl) links⎤) ∗
      OmoAuth x.(ai_γk) x.(ai_γks) (1/2)%Qp Ek omok stlistk _ ∗
      OmoAuth x.(ai_γk) x.(ai_γks) (1/2)%Qp Ek omok stlistk _ ∗
      OmoTokenW x.(ai_γk) 0 ∗
      OpEdgeInv x.(ai_γk) x.(ai_γko) {[0]} ∗
      ⎡mono_list_auth_own x.(ai_γkg) (1/2)%Qp GL⎤ ∗ ⎡mono_list_auth_own x.(ai_γkg) (1/2)%Qp GL⎤ ∗
      ⎡mono_list_auth_own x.(ai_γgl) (1/2)%Qp links⎤ ∗ ⎡mono_list_auth_own x.(ai_γgl) (1/2)%Qp links⎤
      )%I with "[]" as ">(%OL & %EQOL & BIGOL)".
  { set diff := Z.to_nat (ub - lb).
    have EQub : (ub = lb + Z.of_nat diff)%Z by lia. rewrite EQub. clear EQub LTlbub.
    move: diff => diff. iInduction diff as [|diff] "IH".
    - iModIntro. iExists []. iSplit; [|by iApply big_sepL_nil]. iPureIntro.
      rewrite (_: (lb + 0%nat - 1 = lb - 1)%Z); [|lia].
      rewrite /Zseq (_: Z.to_nat (lb - 1 - lb + 1) = 0); [|lia]. simpl. done.
    - iMod "IH" as (OL) "[%EQOL BIGOL]".
      iMod (mono_list_own_alloc links) as (γgl) "[[Hγgl Hγgl'] #Hγgl◯]".
      set GL : list (gname * per_key_state) := [(γgl, (None, V1))].
      iMod (mono_list_own_alloc GL) as (γkg) "[[Hγkg Hγkg'] #Hγkg◯]".

      iMod (OmoAuth_alloc_no_Token eVop (None, V1)) as (γk γks) "(M● & #⊒M@V1 & #e✓eV & _ & WCOMMIT)";
        [by apply per_key_step_Init|done|].
      iDestruct (OmoHbToken_finish with "M●") as "[M● M●']".

      iMod (OpEdgeInv_alloc γk) as (γko) "OEI".
      iMod (key_op_observed_link _ _ _ _ _ _ (Link γlh 0) with "OEI e✓eV []") as "[OEI #OE]".
      { set_solver-. }
      { iFrame "NINIT_γlh@V1". simpl.
        iExists _. iFrame "⊒Mlh@V1".
        iApply view_at_objective_iff. iApply big_sepS_singleton.
        iExists 0. iSplitL; [|iPureIntro; set_solver-].
        iApply (OmoEq_get_from_Einfo with "elh✓eVlh"). }

      iModIntro. iExists (OL ++ [mkAInfo (lb + length OL)%Z γk γks γko γkg γgl]). iSplit.
      + iPureIntro. destruct diff.
        * rewrite /Zseq (_: Z.to_nat (lb + 0%nat - 1 - lb + 1) = 0) in EQOL; [|lia]. simpl in EQOL.
          destruct OL; [|done].
          rewrite /Zseq (_: Z.to_nat (lb + 1%nat - 1 - lb + 1) = 1); [|lia]. simpl.
          rewrite (_: (lb + 0%nat)%Z = (0%nat + lb)%Z); [|lia]. done.
        * rewrite (Zseq_split _ (lb + diff)); try lia. rewrite !fmap_app EQOL /=.
          rewrite (_: (lb + S diff - 1 = lb + diff)%Z); [|lia].
          rewrite {3}/Zseq (_: Z.to_nat (lb + S (S diff) - 1 - (lb + diff + 1) + 1) = 1); [|lia].
          apply (f_equal length) in EQOL as EQLen.
          rewrite /Zseq !fmap_length seq_length (_: Z.to_nat (lb + S diff - 1 - lb + 1) = diff + 1) in EQLen; [|lia].
          rewrite /= (_: (0%nat + (lb + diff + 1))%Z = (lb + length OL)%Z); [|lia]. done.
      + iApply big_sepL_snoc. iFrame "BIGOL". simpl.
        rewrite (_: ∅ ∪ {[0]} = {[0]}); [|set_solver-].
        iFrame "M● M●' WCOMMIT ⊒M@V1 Hγkg Hγkg' Hγkg◯ Hγgl Hγgl' Hγgl◯ OEI OE".
        iPureIntro. done. }

  iDestruct (big_sepL_sep with "BIGOL") as "[#BIG1 BIG2]".
  iDestruct (big_sepL_sep with "BIG2") as "[BIG2 BIG3]".
  iDestruct (big_sepL_sep with "BIG3") as "[BIG3 BIG4]".
  iDestruct (big_sepL_sep with "BIG4") as "[BIG4 BIG5]".
  iDestruct (big_sepL_sep with "BIG5") as "[BIG5 BIG6]".
  iDestruct (big_sepL_sep with "BIG6") as "[BIG6 BIG7]".
  iDestruct (big_sepL_sep with "BIG7") as "[BIG7 BIG8]".
  iDestruct (big_sepL_sep with "BIG8") as "[BIG8 BIG9]".

  (* Allocate ghost resources *)
  iMod (@ghost_map_alloc_empty _ Z (gname * gname * gname * gname)) as (γkn) "Hγkn".
  iMod (@ghost_map_alloc_empty _ loc nat) as (γp) "Hγp".
  iMod (@ghost_map_alloc_empty _ loc gname) as (γgn) "Hγgn".
  iMod (@mono_list_own_alloc event_id _ _ [0]) as (γwh) "[[Hγwh Hγwh'] #Hγwh◯]".
  iMod (@mono_list_own_alloc event_id _ _ [0]) as (γwt) "[[Hγwt Hγwt'] #Hγwt◯]".
  iMod (meta_set _ _ (0, γwh) nroot with "HMlh") as "#HMlh"; [solve_ndisj|].
  iMod (meta_set _ _ (lb, 1%Z, V1) nroot with "HMlh₁") as "#HMlh₁"; [solve_ndisj|].
  iMod (meta_set _ _ (0, γwt) nroot with "HMlt") as "#HMlt"; [solve_ndisj|].
  iMod (meta_set _ _ (ub, 1%Z, V1) nroot with "HMlt₁") as "#HMlt₁"; [solve_ndisj|].

  iMod (ghost_map_insert lh 0 with "Hγp") as "[Hγp lh↪γp]"; [done|].
  iMod (ghost_map_insert lt 0 with "Hγp") as "[Hγp lt↪γp]"; [by rewrite lookup_insert_ne|].
  iMod (ghost_map_insert_persist lh γlh with "Hγgn") as "[Hγgn #lh↪γlh]"; [done|].
  iMod (ghost_map_insert_persist lt γlt with "Hγgn") as "[Hγgn #lt↪γlt]"; [by rewrite lookup_insert_ne|].
  iAssert (NodeTracked' γr γgn γlh lh)%I with "[]" as "#Tlh"; [iFrame "#"|].
  iAssert (NodeTracked' γr γgn γlt lt)%I with "[]" as "#Tlt"; [iFrame "#"|].
  iMod (own_alloc (to_agree (γkn, γr, γp, γgn, lb, ub))) as (γg) "#Hγg"; [done|].

  (* Initialize invariant *)
  set OLkN : list (Z * (gname * gname * gname * gname)) :=
    (λ x, (x.(ai_key), (x.(ai_γk), x.(ai_γks), x.(ai_γko), x.(ai_γkg)))) <$> OL.
  set kN := @list_to_map Z _ (gmap Z _) _ _ OLkN.

  iAssert (|==> ⎡ghost_map_auth γkn 1 kN⎤ ∗
    [∗ list] x ∈ OL, ⎡x.(ai_key) ↪[γkn]□ (x.(ai_γk), x.(ai_γks), x.(ai_γko), x.(ai_γkg))⎤)%I
    with "[Hγkn]" as ">[Hγkn #BIG10]".
  { iClear "#".
    have [diff EQub] : ∃ (diff : nat), (ub = lb + Z.of_nat diff)%Z.
    { exists (Z.to_nat (ub - lb)). lia. }
    rewrite EQub in EQOL. clear EQub LTlbub.
    subst kN OLkN.
    iInduction diff as [|diff] "IH" forall (OL EQOL).
    { rewrite /Zseq in EQOL.
      rewrite (_: Z.to_nat (lb + Z.of_nat 0 - 1 - lb + 1)%Z = 0) in EQOL; [|lia].
      simpl in EQOL. destruct OL; [|done].
      simpl. iModIntro. iFrame "Hγkn". }

    destruct (decide (diff = 0)) as [->|NEQdiff].
    { rewrite /Zseq (_: Z.to_nat (lb + Z.of_nat 1 - 1 - lb + 1) = 1) in EQOL; [|lia].
      rewrite /= (_: Z.of_nat 0 + lb = lb)%Z in EQOL; [|lia].
      destruct OL as [|ainfo OL]; [done|]. destruct OL; [|done].
      destruct ainfo as [k γk γks γko γkg γgl]. inversion EQOL. subst k. clear EQOL.

      iMod (ghost_map_insert_persist lb (γk, γks, γko, γkg) with "Hγkn") as "[Hγkn #ELEM]"; [done|].
      iModIntro. simpl. iFrame "Hγkn ELEM". }

    rewrite (Zseq_split lb (lb + diff - 1)%Z (lb + S diff - 1)%Z) in EQOL; [|lia|lia].
    rewrite (_: Zseq (lb + diff - 1 + 1) (lb + S diff - 1) = [lb + diff])%Z in EQOL; last first.
    { rewrite /Zseq (_: Z.to_nat (lb + Z.of_nat (S diff) - 1 - (lb + Z.of_nat diff - 1 + 1) + 1) = 1); [|lia].
      simpl. rewrite (_: Z.of_nat 0 + (lb + Z.of_nat diff - 1 + 1) = lb + Z.of_nat diff)%Z; [|lia]. done. }

    destruct OL as [|ainfo OL] using rev_ind.
    { exfalso. apply (f_equal length) in EQOL.
      rewrite !fmap_length app_length /= in EQOL. lia. }
    clear IHOL. rewrite fmap_app in EQOL.

    apply app_inj_2 in EQOL; [|by rewrite fmap_length /=].
    destruct EQOL as [EQOL EQ].
    destruct ainfo as [k γk γks γko γkg γgl].
    inversion EQ. subst k. clear EQ.

    iMod ("IH" $! OL with "[] Hγkn") as "[Hγkn BIG]"; [iPureIntro; done|].

    iMod (ghost_map_insert_persist (lb + diff)%Z (γk, γks, γko, γkg) with "Hγkn")
      as "[Hγkn #ELEM]".
    { apply not_elem_of_list_to_map. unfold not. intros H.
      rewrite elem_of_list_lookup in H. destruct H as [i Hi].
      rewrite !list_lookup_fmap in Hi.

      destruct (OL !! i) eqn:OLi; [|done].
      rename a into ainfo.
      apply (f_equal ((!!) i)) in EQOL as OLi'.
      rewrite list_lookup_fmap OLi in OLi'.

      simpl in Hi. simpl in OLi'.
      rewrite OLi' in Hi.
      apply lookup_Zseq_Some in Hi as COND. lia. }

    iModIntro. rewrite fmap_app /= list_to_map_snoc; last first.
    { unfold not. intros H.
      rewrite elem_of_list_lookup in H. destruct H as [i Hi].
      rewrite !list_lookup_fmap in Hi.

      destruct (OL !! i) eqn:OLi; [|done].
      rename a into ainfo.
      apply (f_equal ((!!) i)) in EQOL as OLi'.
      rewrite list_lookup_fmap OLi in OLi'.

      simpl in Hi. simpl in OLi'.
      rewrite OLi' in Hi.
      apply lookup_Zseq_Some in Hi as COND. lia. }

    iFrame "Hγkn". iApply big_sepL_snoc. iFrame "BIG ELEM". }

  iAssert (⌜ NoDup OLkN.*1 ⌝)%I with "[]" as %NODUP.
  { clear EQOL. iClear "BIG10".
    have [i Hi] : ∃ i, OLkN.*1 = drop (length OLkN - i) OLkN.*1.
    { exists (length OLkN). rewrite (_: length OLkN - length OLkN = 0); [|lia].
      rewrite drop_0. done. }
    rewrite Hi. clear Hi.
    iInduction i as [|i] "IH".
    - iPureIntro. rewrite Nat.sub_0_r drop_ge; [constructor|]. rewrite !fmap_length. lia.
    - iDestruct "IH" as %H. destruct (le_lt_dec (length OLkN) i) as [LE|LT].
      + iPureIntro. rewrite (_: length OLkN - i = 0) in H; [|lia].
        rewrite (_: length OLkN - S i = 0); [|lia]. done.
      + have [x Hx] : is_Some (OLkN !! (length OLkN - S i)) by rewrite lookup_lt_is_Some; lia.
        erewrite drop_S; [|by rewrite list_lookup_fmap Hx].
        rewrite (_: S (length OLkN - S i) = length OLkN - i); [|lia].

        iAssert (⌜ x.1 ∉ drop (length OLkN - i) OLkN.*1 ⌝)%I with "[]" as %NIN.
        { iIntros (IN).
          rewrite elem_of_list_lookup in IN. destruct IN as [j Hj].
          rewrite lookup_drop in Hj.
          rewrite list_lookup_fmap_Some in Hj. des.
          rewrite list_lookup_fmap_Some in Hj. des. subst y. simpl in *.
          iDestruct (big_sepL_lookup with "BIG1") as "H"; [exact Hj|].
          iDestruct "H" as "[%EQ _]".

          rewrite list_lookup_fmap_Some in Hx. des. subst x. simpl in *.

          iDestruct (big_sepL_lookup with "BIG1") as "H"; [exact Hx|].
          iDestruct "H" as "[%EQ' _]". lia. }

        iPureIntro. constructor; try done. }

  iAssert (PerKeyOmoInv γkn γr kN)%I with "[BIG2 BIG5 BIG6 BIG8]" as "HkN".
  { rewrite /PerKeyOmoInv big_opM_map_to_list map_to_list_to_map; [|done].
    iCombine "BIG1 BIG2" as "BIG". rewrite -big_sepL_sep.
    iCombine "BIG BIG5" as "BIG". rewrite -big_sepL_sep.
    iCombine "BIG BIG6" as "BIG". rewrite -big_sepL_sep.
    iCombine "BIG BIG8" as "BIG". rewrite -big_sepL_sep.
    iCombine "BIG BIG10" as "BIG". rewrite -big_sepL_sep.
    iApply big_sepL_fmap. iApply (big_sepL_impl with "BIG"). iModIntro. iIntros (???) "H".
    iDestruct "H" as "[[[[[(%Pures & #⊒M & #OE & #GL◯ & #links◯) M●] OEI] GL●] links●] #ELEM]".

    iDestruct (OmoSnapOmo_get with "M●") as "#M◯".
    repeat iExists _. iFrame "ELEM OEI GL● M●". iSplitR; [iPureIntro; done|].
    iSplitR; last iSplitL.
    - iPureIntro. intros e. split.
      + intros eIN. rewrite elem_of_singleton in eIN. subst e. done.
      + intros Eke. rewrite lookup_lt_is_Some /= in Eke.
        have ? : e = 0 by lia. subst e. set_solver-.
    - iApply big_sepL_singleton. repeat iExists _. iFrame "GL◯ links●".
      iSplitL; last iSplitL.
      + iPureIntro. simpl. split_and!; try done. lia.
      + iIntros (i j li lj) "(%Hli & %Hlj & %LTij)".
        destruct i; [|done]. destruct j; [|done]. lia.
      + iApply big_sepL_singleton. rewrite take_0. iApply big_sepL_nil. done.
    - iIntros (e eidx Heidx). destruct eidx.
      { rewrite lookup_omo_ro_event /= in Heidx. by destruct gen. }
      rewrite lookup_omo_wr_event /= in Heidx. destruct gen; [|done].
      inversion Heidx. subst e. clear Heidx.

      iDestruct (mono_list_idx_own_get 0 with "GL◯") as "IDX"; [done|].
      repeat iExists _. iFrame "IDX links◯ OE". iPureIntro. set_solver-. }

  iAssert (NodesInv γr γkn γp γgn {[γlt; γlh]} lb ub lh)%I
    with "[Mlh● Mlt● lh₁↦ lt₁↦ lh₂↦ lt₂↦ omolh↦ omolt↦ Hγwh' Hγwt' lh↪γp lt↪γp]" as "Hnodes".
  { iApply big_sepS_insert; [set_solver|]. iSplitL "Mlt● lt₁↦ lt₂↦ omolt↦ Hγwt' lt↪γp".
    - repeat iExists _. iFrame "Mlt● omolt↦ HMlt HMlt₁ Hγwt' Tlt".
      rewrite decide_False; [|lia]. iSplitR; [done|]. iSplitL "lt₁↦ lt₂↦"; last iSplitR.
      + iFrame "NINIT_γlt@V1". iSplitR; last iSplitL "lt₁↦". 2,3: iExists _; done.
        iExists _. iFrame "⊒Mlt@V1". iApply view_at_objective_iff.
        iApply big_sepS_singleton. iExists 0. iSplitL; [|iPureIntro; set_solver-].
        iApply (OmoEq_get_from_Einfo with "elt✓eVlt").
      + iExists _. iFrame "elt✓eVlt". iPureIntro. rewrite eVltEV. done.
      + repeat iExists _. iFrame "elt✓eVlt". rewrite eVltEV. iSplit; [done|]. simpl. iFrame.
    - iApply big_sepS_singleton. repeat iExists _. iFrame "Mlh● omolh↦ HMlh HMlh₁ Hγwh' Tlh".
      rewrite decide_True; [|lia]. iSplitR; [done|]. iSplitL "lh₁↦ lh₂↦"; last iSplitR.
      + iFrame "NINIT_γlh@V1". iSplitR; last iSplitL "lh₁↦". 2,3: iExists _; done.
        iExists _. iFrame "⊒Mlh@V1". iApply view_at_objective_iff.
        iApply big_sepS_singleton. iExists 0. iSplitL; [|iPureIntro; set_solver-].
        iApply (OmoEq_get_from_Einfo with "elh✓eVlh").
      + iApply big_sepL_singleton. repeat iExists _.
        iFrame "elh✓eVlh HMlt₁ Tlt elh↦ₗγlt ⊒Mlh@V1".
        rewrite eVlhEV decide_True; [|done]. iSplit. { iPureIntro. split; [done|]. by left. }
        iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
        iApply big_sepL_forall. iIntros (???).
        apply (f_equal ((!!) (S k))) in EQOL.
        rewrite (Zseq_split _ lb) in EQOL; try lia.
        rewrite {1}/Zseq (_: Z.to_nat (lb - lb + 1) = 1) in EQOL; [|lia].
        rewrite /= H in EQOL.
        rewrite list_lookup_fmap_Some in EQOL. des.
        iDestruct (big_sepL_lookup with "BIG1") as "H"; [exact EQOL|].
        iDestruct "H" as "(%Pures & ⊒M & OE & GL◯ & links◯)". des.
        iDestruct (big_sepL_lookup with "BIG10") as "ELEM"; [exact EQOL|].
        iExists 0,V1. iSplitL; [|done].
        repeat iExists _. rewrite EQOL0 Pures. iFrame "ELEM links◯".
        iDestruct (mono_list_idx_own_get 0 with "GL◯") as "IDX"; [done|].
        iFrame "IDX". iPureIntro. set_solver-.
      + repeat iExists _. iFrame "elh✓eVlh". rewrite eVlhEV. iSplit; [done|]. iFrame. }

  set LP := [lh; lt].
  iAssert (LatestPath γkn γr γp γgn LP)%I with "[BIG7 BIG9 PBlt Hγwh]" as "HLP".
  { subst LP. rewrite /LatestPath /=. iSplitL; last first.
    { iSplit; [|done]. iIntros (??). done. }

    iIntros (??). inversion H. subst node'. clear H.
    repeat iExists _. iFrame "Tlh Tlt elh✓eVlh HMlh Hγwh HMlh₁ HMlt₁ PBlt".
    rewrite eVlhEV. iSplit; [done|]. iSplit; [done|]. iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
    iCombine "BIG1 BIG7" as "BIG". rewrite -big_sepL_sep.
    iCombine "BIG BIG9" as "BIG". rewrite -big_sepL_sep.
    iCombine "BIG BIG10" as "BIG". rewrite -big_sepL_sep.
    rewrite -EQOL. iApply big_sepL_fmap. iApply (big_sepL_impl with "BIG"). iModIntro.
    iIntros (???) "[[[(%Pures & #⊒M & #OE & #GL◯ & #links◯) GL●] links●] #ELEM]".

    iExists [(x.(ai_γgl),(None, V1))],None,V1. iSplitL.
    - repeat iExists _. iFrame "ELEM GL● links●".
      iPureIntro. split_and!; try done.
    - iPureIntro. rewrite Pures. destruct k.
      + rewrite decide_True; [|lia]. simpl. split_and!; try done.
      + rewrite decide_False; [|lia]. done. }

  iAssert (LnodeInv LP ub)%I with "[]" as "#HLnode".
  { repeat iExists _. iFrame "HMlt₁". done. }

  have VALdom : dom_valid (dom kN) lb ub.
  { rewrite /dom_valid. intros. subst kN. rewrite dom_list_to_map_L elem_of_list_to_set elem_of_list_lookup.
    apply (f_equal ((!!) (Z.to_nat (z - lb)))) in EQOL.
    rewrite /Zseq (list_lookup_fmap _ (seq 0 _)) lookup_seq_lt /= in EQOL; [|lia].
    rewrite (_: (Z.to_nat (z - lb) + lb)%Z = z) in EQOL; [|lia].
    exists (Z.to_nat (z - lb)). subst OLkN.
    rewrite list_lookup_fmap in EQOL.
    destruct (OL !! (Z.to_nat (z - lb))) eqn:HOL; [|done].
    destruct a. inversion EQOL. subst z.
    rewrite !list_lookup_fmap HOL /=. done. }

  iMod (inv_alloc (harrisN N) _ (HarrisInternalInv γg lh) with "[-HΦ BIG3 BIG4]") as "#HInv".
  { iNext. do 7 iExists _. iExists {[γlt; γlh]},_,{[lt; lh]},_.
    iFrame "Hγg Hγr Hγkn Hnodes HLP HLnode Hγgn HkN".
    rewrite gset_to_gmap_union_singleton {1}(_: {[lh]} = {[lh]} ∪ ∅); [|set_solver-].
    rewrite gset_to_gmap_union_singleton gset_to_gmap_empty. iFrame "Hγp".
    iSplit; last (iPureIntro; split_and!; try done).
    - iApply big_sepM_insert; [by rewrite lookup_insert_ne|]. iFrame "#".
      iApply big_sepM_insert; [done|]. iFrame "#". done.
    - rewrite /LP_valid. intros. set_solver.
    - set_solver-. }

  iModIntro. iApply ("HΦ" $! γg lh V1). iFrame "⊒V1".
  iSplitR; [iPureIntro; solve_lat|].

  iCombine "BIG1 BIG3" as "BIG". rewrite -big_sepL_sep.
  iCombine "BIG BIG4" as "BIG". rewrite -big_sepL_sep.
  iCombine "BIG BIG10" as "BIG". rewrite -big_sepL_sep.
  iClear "BIG1 BIG10 ". rewrite -(take_drop 1 OL).
  iDestruct (big_sepL_app with "BIG") as "[_ BIG]".
  rewrite (_: length (take 1 OL) = 1); last first.
  { rewrite take_length. apply (f_equal length) in EQOL.
    rewrite /Zseq !fmap_length seq_length in EQOL. lia. }

  have [i EQi] : ∃ i, i = Z.to_nat (ub - lb - 1) by eexists.
  rewrite (_: Zseq (lb + 1) (ub - 1) = take i (Zseq (lb + 1) (ub - 1))); last first.
  { rewrite take_ge; [done|]. rewrite /Zseq fmap_length seq_length. lia. }
  rewrite (_: drop 1 OL = take i (drop 1 OL)); last first.
  { rewrite take_ge; [done|]. rewrite drop_length.
    apply (f_equal length) in EQOL. rewrite /Zseq !fmap_length seq_length in EQOL.
    rewrite EQi EQOL. lia. }

  clear EQi. iInduction i as [|i] "IH".
  { rewrite !take_0. iApply big_sepL_nil. done. }

  destruct (le_lt_dec (Z.to_nat (ub - lb - 1)) i) as [CONDi|CONDi].
  { rewrite take_ge; last first.
    { rewrite drop_length. apply (f_equal length) in EQOL.
      rewrite /Zseq !fmap_length seq_length in EQOL. lia. }
    rewrite take_ge; last first.
    { rewrite /Zseq fmap_length seq_length. lia. }
    rewrite take_ge; last first.
    { rewrite drop_length. apply (f_equal length) in EQOL.
      rewrite /Zseq !fmap_length seq_length in EQOL. lia. }
    rewrite take_ge; last first.
    { rewrite /Zseq fmap_length seq_length. lia. }
    iApply ("IH" with "BIG"). }

  have [ainfo Hi] : is_Some ((drop 1 OL) !! i).
  { rewrite lookup_lt_is_Some drop_length.
    apply (f_equal length) in EQOL.
    rewrite /Zseq !fmap_length seq_length in EQOL. lia. }
  destruct ainfo as [k γk γks γko γkg γgl].
  erewrite (take_S_r (drop 1 OL) i); [|done].
  iDestruct (big_sepL_snoc with "BIG") as "[BIG H]". simpl.
  iDestruct "H" as "[[[(_ & #⊒Mk@V1 & _) M●] WCOMMIT] #k↪γ]".
  iDestruct ("IH" with "BIG") as "BIG".

  have Hi' : Zseq (lb + 1) (ub - 1) !! i = Some k.
  { rewrite lookup_drop in Hi.
    apply (f_equal ((!!) (1 + i))) in EQOL as Hi'.
    rewrite list_lookup_fmap Hi /= in Hi'. symmetry in Hi'.

    rewrite /Zseq list_lookup_fmap lookup_seq_lt in Hi'; [|lia].
    inversion Hi'. subst k.
    rewrite /Zseq list_lookup_fmap lookup_seq_lt; [|lia].
    simpl. rewrite (_: i + (lb + 1) = S i + lb)%Z; [|lia]. done. }
  erewrite take_S_r; [|done].
  iApply big_sepL_snoc. iFrame "BIG".
  iSplitL; [repeat iExists _; iFrame "∗#"|].
  repeat iExists _. iFrame "Hγg k↪γ HInv Tlh Iγh HMlh₁ ⊒V1".
  iDestruct (view_at_elim with "⊒V1 ⊒Mk@V1") as "$". iSplitL.
  - iExists _. iDestruct (view_at_elim with "⊒V1 ⊒Mlh@V1") as "$".
    iApply big_sepS_singleton. iExists 0. iSplitL; [|iPureIntro; set_solver-].
    iApply (OmoEq_get_from_Einfo with "elh✓eVlh").
  - apply lookup_Zseq_Some in Hi'. iPureIntro. lia.
Qed.

End Harris_new.
