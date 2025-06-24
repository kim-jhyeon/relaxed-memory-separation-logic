From iris.algebra Require Import auth gset.
From iris.base_logic.lib Require Import invariants ghost_map ghost_var.
From iris.proofmode Require Import tactics.
From gpfsl Require Import proofmode notation.
From gpfsl.examples.smr Require Import spec_slot_bag_onat spec_retired_list.
From gpfsl.examples.smr.helpers Require Import map set.
From gpfsl.examples.smr.logic Require Import token2 coP_ghost_map epoch_history mono_nats ghost_vars reclamation dvcinv.
From gpfsl.examples.smr.rcu Require Import code base_spec base_proof_def_lemma.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc.
From iris.prelude Require Import prelude.
From gpfsl.logic Require Import logatom atomics invariants.

Set Printing Projections.

Section rcu_guard_drop.
Context `{!noprolG Σ, !atomicG Σ, !rcuG Σ}.
Notation vProp := (vProp Σ).
Notation iProp := (iProp Σ).
Local Open Scope nat_scope.

Context (N : namespace) (DISJN : N ## histN).

Context (sbs : slot_bag_spec Σ) (rls : retired_list_spec Σ).

Implicit Types
  (γd γsb γrl γtok γinfo γptrs γrs γU γR γV γe_nums γc_a : gname)
  (γsg γfen γuniq γge γges γeh γgeh γav : gname)
  (* (ptr, size, cinv name, initial view) *)
  (info : gmap aid (loc * nat * gname * view))
  (ptrs : gmap loc aid)
  (size_a : nat)
  (sbvmap : gmap loc (list (option nat * view)))
  (slist : list loc)
  (rL : list (loc * nat * nat))
  (ehist ehistF gehist gehistF : list (gset positive))
  (retired unlinked : gset aid)
  (ty : smr.common.type Σ)
  (SG : list gname)
  (hfen : HistFence_type) (Hfen : list HistFence_type)
  (Vi_a : view)
  (MaV : gmap aid view)
  .

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Lemma guard_drop_spec :
  guard_drop_spec' N code.rcu_guard_drop (BaseGuard N sbs rls).
Proof.
  rewrite /guard_drop_spec'. intros. iIntros "G HΦ".

  (* FIXME: completely duplicated proof of `base_proof_guard_deactivate.v` until the final step.
      This is due to executing the same command with same resources.
      Maybe removing code duplication by adding intermediate functions help *)
  iDestruct "G" as (??????????????????? g_slot g_si g_vs g_e g_ehistF g_gehistF)
    "(%Hγd & #D & g↦ & g₁↦ & †g & Slot & #⊒g_vs & #⊒g_vs_last & #GAS & %LASTg_vs & g_si=g_e & H)".
  iDestruct "H" as "(g_si↦γV & g_si'↦γV & eG & geG & #eGf & %EQrV & #geGf & H)".
  iDestruct "H" as "([%EQg_e %EQlen_g_gehistF] & BIGrV & Hγg & %DISJ_G_rV & Toks & Protected_G)".
  iPoseProof "D" as (?) "[⊒Vbrcu Inv]".

  wp_lam. wp_pure _ credit:"£". rewrite -[Z.to_nat 0]/(0%nat). wp_read. wp_let.
  iDestruct "⊒g_vs_last" as (V0) "[⊒V0 %LASTg_vs']".
  have LASTg_vs'' : last g_vs = Some (Some g_e, V0).
  { destruct (last g_vs) eqn:Hlast; last first.
    { rewrite fmap_last Hlast in LASTg_vs. done. }
    rewrite !fmap_last !Hlast in LASTg_vs LASTg_vs'.
    destruct p as [x y]. inversion LASTg_vs. inversion LASTg_vs'. done. }
  clear LASTg_vs LASTg_vs'. rename LASTg_vs'' into LASTg_vs.

  iCombine "eG geG" as "G".
  iDestruct (view_at_intro_incl with "G ⊒V0") as (V0') "(#⊒V0' & %LeV0V0' & G@V0')".

  (* Inv access 1: execute `slot_unset` *)
  have DISJslotN : (rcu_slotN N) ## histN by solve_ndisj.
  awp_apply (sbs.(slot_unset_spec) _ _ _ _ _ _ _ (rcu_slotN N) DISJslotN with "Slot ⊒V0'").
  Local Opaque RcuDomainInternal.
  iInv "Inv" as "H".
  Local Transparent RcuDomainInternal.
  iDestruct "H" as (?????????????????? info1 ptrs1 sbvmap1 slist1 rL1 ehist1
    gehist1 MaV1 Hfen1 Eg1 omog1 mog1 Vbg1) "H".
  iDestruct "H" as "(>%Hγd' & >Hγinfo●1 & >Hγptrs●1 & >Hγeh●1 & H)".
  iDestruct "H" as "(>Hγgeh●1 & >%EQlengehist1 & >Hγrs●1 & >Hγav●1 & >%EQdomMaV1 & #ARE1 & >Hγsb●1 & H)".
  iDestruct "H" as "(>Hγrl●1 & (>Hγfen●1 & >#HFMono1 & #HFR1) & >GEI1 & >SI1 & >UF1 & >%Subehist1info1 & H)".
  iDestruct "H" as "(>[%VALlenehist1 %EQlenomog1] & >Hγge●1 & >d₂↦ & >#GEMI1 & >d↦ & >d₁↦ & >#SRI@Vbrcu & H)".
  iDestruct "H" as "(API1 & >RecInfo1 & BIG_rL1 & >%COND_info1_ptrs1)".
  smr.helpers.encode.encode_agree Hγd.
  set R1 := fold_hist ehist1.
  set ge1 := length ehist1 - 1.

  iAaccIntro with "Hγsb●1".
  { iIntros "Hγsb●1". iModIntro. iSplitL "Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
      Hγav●1 Hγfen●1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1".
    - repeat iExists _. iFrame "Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
        Hγav●1 Hγfen●1 ARE1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1".
      iFrame"HFR1 HFMono1 SRI@Vbrcu GEMI1". iPureIntro. split_and!; try done.
    - iFrame. }

  iIntros "([%slist1g_si %sbvmap1g_slot] & Hγsb●1 & Slot)".

  (* Return `dvcinv_tok`s to `Protected` invariant and restore ⎡ toks ... ⎤ for this slot *)
  iAssert (|={_}=> ⎡ toks γtok (⊤ ∖ gset_to_coPset rV) {[sid g_si]} ⎤)%I with "[Toks Protected_G]" as ">Toks".
  { iClear "#". iInduction G as [|l a G] "IH" using map_ind.
    { iModIntro. rewrite range_empty gset_to_coPset_empty difference_empty_L. iFrame "Toks". }

    iDestruct (big_sepM_insert with "Protected_G") as "[H Protected]"; [done|].
    iDestruct "H" as "[_ (%&%&%& a↪γinfo & l↪γptrs & dtok & Ex)]".
    iMod (exchange_return_ptr with "Ex l↪γptrs dtok") as "Tok"; [solve_ndisj|].

    have aNINrV : a ∉ gset_to_coPset rV.
    { rewrite not_elem_of_gset_to_coPset. unfold not. intros IN.
      have H' : a ∉ range (<[l:=a]> G) by set_solver +IN DISJ_G_rV.
      apply H'. rewrite range_insert; [|done]. set_solver-. }

    destruct (decide (a ∈ gset_to_coPset (range G))) as [aING|aNING].
    { rewrite (_: ⊤ ∖ gset_to_coPset rV ∖ gset_to_coPset (range (<[l:=a]> G))
                = ⊤ ∖ gset_to_coPset rV ∖ gset_to_coPset (range G)); last first.
      { rewrite range_insert; [|done]. rewrite gset_to_coPset_union gset_to_coPset_singleton.
        set_solver +aNINrV aING. }

      iMod ("IH" with "[] Toks Protected") as "Toks".
      { iPureIntro. rewrite range_insert in DISJ_G_rV; [|done].
        rewrite disjoint_intersection_L. rewrite disjoint_intersection_L in DISJ_G_rV.
        rewrite intersection_union_r_L in DISJ_G_rV. set_solver +DISJ_G_rV. }
      iModIntro. iFrame "Toks". }

    iCombine "Toks Tok" as "Toks".
    rewrite toks_union_1; last first.
    { rewrite range_insert; [|done].
      rewrite gset_to_coPset_union gset_to_coPset_singleton. set_solver-. }

    rewrite (_: ⊤ ∖ gset_to_coPset rV ∖ gset_to_coPset (range (<[l:=a]> G)) ∪ {[a]}
              = ⊤ ∖ gset_to_coPset rV ∖ gset_to_coPset (range G)); last first.
    { rewrite range_insert; [|done].
      rewrite gset_to_coPset_union gset_to_coPset_singleton.
      rewrite (_: {[a]} ∪ gset_to_coPset (range G) = gset_to_coPset (range G) ∪ {[a]}); [|set_solver-].
      rewrite -difference_difference_l_L. rewrite diff_join_again; [done|]. set_solver +aNINrV aNING. }

    iMod ("IH" with "[] Toks Protected") as "Toks".
    { iPureIntro. rewrite range_insert in DISJ_G_rV; [|done].
      rewrite disjoint_intersection_L. rewrite disjoint_intersection_L in DISJ_G_rV.
      rewrite intersection_union_r_L in DISJ_G_rV. set_solver +DISJ_G_rV. }
    iModIntro. iFrame "Toks". }

  set sbvmap1' := <[g_slot:=g_vs ++ [(None, V0')]]> sbvmap1.
  iDestruct (epoch_history_auth_guard with "Hγeh●1 [G@V0']") as %LTg_eehist1.
  { iDestruct (view_at_elim with "⊒V0' G@V0'") as "[$ _]". }
  iDestruct (slot_infos_mono_nats_auth_lb with "SI1 g_si=g_e") as %LEpge1g_e.
  iDestruct (sbs.(SlotBag_NoDup) with "Hγsb●1") as %NDslist1.
  iDestruct (sbs.(Slot_SeenSlot) with "Slot") as "#SeenSlot".
  have NZg_vs : length g_vs ≠ 0 by destruct g_vs; try done; simpl; lia.

  (* Restore `GhostEpochInformations` invariant before closing the invariant *)
  iAssert (|==> GhostEpochInformations sbs γsb γV γeh γgeh γe_nums lBag ge1 slist1 sbvmap1' ∗
    SlotInfos γV γtok γeh γe_nums γfen slist1 sbvmap1' ge1 ∗
    ⎡ (⊤, {[sid g_si]}) ↦P2[γV]{ 1/2/2 } false ⎤)%I
    with "[GEI1 SI1 g_si↦γV g_si'↦γV g_si=g_e Toks G@V0']" as ">(GEI1 & SI1 & g_si↦γV)".
  { iDestruct "GEI1" as "(GEI1a & GEI1b & GEI1c & GEI1d)".
    iDestruct "SI1" as (reclaimable1) "(#SI1a & SI1b & SI1c & SI1d & SI1e)".

    (* Case analysis: If guard's epoch (`g_e`) is the same as the global epoch (`ge1`)? *)
    (* If yes, we need long proof lines for updating `GE_minus` resource for `ge1`.
       Otherwise, we have to update `GE_minus` resource for `ge1-1` *)
    (* Note that proofs of both cases are nearly identical, except that we are dealing with different indices *)
    destruct (decide (g_e = ge1)) as [->|NEQg_ege1].
    - iDestruct "GEI1c" as "(GEI1c₁ & GEI1c₂ & GEI1c₃ & GEI1c₄)".
      iCombine "g_si↦γV g_si'↦γV g_si=g_e Toks G@V0'" as "RES".
      iDestruct (into_big_sepL slist1 g_si with "RES") as "[_ RES]".
      iCombine "GEI1c₄ SI1e RES" as "BIG".
      iEval (rewrite -!big_sepL_sep) in "BIG".

      iMod (big_sepL_bupd_res _ emp%I _
        (λ si slot, GE_minus_inner sbs γsb γV γeh γgeh γe_nums lBag ge1 sbvmap1' si slot ∗
            SlotInfosInner γV γtok γeh γe_nums γfen sbvmap1' ge1 reclaimable1 si slot ∗
            (if decide (si = g_si)
             then
              ⎡ (⊤, {[sid g_si]}) ↦P2[γV]{1 / 2 / 2} false ⎤
             else emp))%I with "[//] BIG []") as "[_ H]".
      { iModIntro. iIntros (si slot slist1si) "_ (Ginner & Sinner & CASEres)".
        destruct (decide (si = g_si)) as [->|NEQsi]; last first.
        { iModIntro. iSplitR; [done|]. iSplitL "Ginner".
          - iApply (GE_minus_inner_update_unaffected with "Ginner").
            unfold not. intros. subst slot.
            eapply NoDup_lookup in NDslist1 as EQ; [|exact slist1g_si|exact slist1si].
            subst si. done.
          - iSplitL; [|done]. iApply (SlotInfosInner_update_unaffected with "Sinner").
            unfold not. intros. subst slot.
            eapply NoDup_lookup in NDslist1 as EQ; [|exact slist1g_si|exact slist1si].
            subst si. done. }

        rewrite slist1g_si in slist1si. inversion slist1si. subst slot. clear slist1si.
        iDestruct "CASEres" as "(g_si↦γV & g_si↦γV' & Hγe_nums● & Toks & G@V0')".
        iDestruct "Ginner" as (?) "[g_si↦γV'' CASE_Aflag]".
        iDestruct (ghost_vars2_agree with "g_si↦γV g_si↦γV''") as %<-; [set_solver-..|].
        iDestruct "CASE_Aflag" as (?) "[_ Hγe_nums●']". clear vs.

        iDestruct "Sinner" as (???) "((%sbvmap1g_slot' & %Ng_vs & %INCview & %INCepoch & %UBge1) & SMI &
          g_si↦γV''' & g_si↦γV'''' & CASE_Aflag)".
        rewrite sbvmap1g_slot in sbvmap1g_slot'. inversion sbvmap1g_slot'. subst vs. clear sbvmap1g_slot'.

        destruct Aflag; last first.
        { iCombine "g_si↦γV'''' g_si↦γV'''" as "g_si↦γV'''".
          iEval (rewrite -ghost_vars2_delete_1; [|set_solver-]) in "g_si↦γV'''".
          iDestruct (ghost_vars2_agree with "g_si↦γV g_si↦γV'''") as %EQ; [set_solver-..|]. done. }

        iDestruct "CASE_Aflag" as (ehistF fidx hfen) "(Fin & Toks' & Hγe_nums●'' & IDXfidx &
          (%LAST & -> & %hfeng_si & %EQgenhfen))".
        rewrite fmap_last LASTg_vs in LAST. inversion LAST. rename H0 into EQlenehistF. clear LAST.

        iAssert (⌜ g_ehistF = ehistF ⌝)%I with "[-]" as %<-.
        { iDestruct "Fin" as (Vb) "Fin".
          iDestruct (epoch_history_finalized_valid_obj_1 with "Fin eGf") as %CASE.
          iPureIntro. destruct CASE as [PRE|PRE]; [symmetry|];
            (apply prefix_length_eq; [done|]); lia. }

        iAssert (⌜ reclaimable1 ⊆ gset_to_coPset (fold_hist g_ehistF) ⌝)%I with "[-]" as %Subrec1rV.
        { iDestruct "SI1a" as (??) "[Fin' [%LElenehistF ->]]".
          rewrite -gset_to_coPset_subset.
          iAssert (⌜ take (ge1 - 2) ehistF `prefix_of` g_ehistF ⌝)%I
            with "[-]" as %?; [|iPureIntro; by apply fold_hist_prefix].

          iDestruct (epoch_history_finalized_valid_obj_1 with "Fin' eGf") as %CASE.
          destruct CASE as [PRE|PRE].
          { iPureIntro. etransitivity; [|exact PRE]. by apply prefix_take. }

          destruct PRE as [l Hl].
          apply (f_equal (take (ge1 - 2))) in Hl.
          rewrite take_app_le in Hl; [|lia].
          iPureIntro. exists (drop (ge1 - 2) g_ehistF).
          rewrite Hl take_drop. done. }

        iCombine "g_si↦γV g_si↦γV''''" as "g_si↦γV".
        iCombine "g_si↦γV g_si↦γV''" as "g_si↦γV".
        iMod (ghost_vars2_update false with "g_si↦γV") as "[g_si↦γV'' [g_si↦γV g_si↦γV'''']]".

        iCombine "Toks Toks'" as "Toks". subst rV. rewrite toks_union_1; [|set_solver-].
        rewrite (_: (⊤ ∖ gset_to_coPset (fold_hist g_ehistF) ∪ gset_to_coPset (fold_hist g_ehistF) ∖ reclaimable1)
                  = ⊤ ∖ reclaimable1); last first.
        { clear -Subrec1rV. unfold_leibniz. apply set_equiv. intros x. split; intros; [set_solver|].
          destruct (decide (x ∈ gset_to_coPset (fold_hist g_ehistF))); set_solver. }

        iAssert (GE_minus_inner sbs γsb γV γeh γgeh γe_nums lBag ge1 sbvmap1' g_si g_slot)%I
          with "[g_si↦γV'' G@V0']" as "Ginner".
        { repeat iExists _. iFrame. iExists V0'. iFrame. iRight. iExists _. iSplit.
          { iDestruct (view_at_intro with "SeenSlot") as (Vb) "[_ SeenSlot']". iFrame "SeenSlot'". }
          iPureIntro. exists (length g_vs - 1).
          rewrite (_: S (length g_vs - 1) = length g_vs); [|lia].
          rewrite lookup_app_1_eq. split; [|done].
          rewrite list_lookup_fmap lookup_app_l; [|lia].
          rewrite -last_lookup' LASTg_vs. done. }

        iCombine "Hγe_nums● Hγe_nums●''" as "Hγe_nums●".
        iCombine "Hγe_nums● Hγe_nums●'" as "Hγe_nums●".
        iAssert (SlotInfosInner γV γtok γeh γe_nums γfen sbvmap1' ge1 reclaimable1 g_si g_slot)%I
          with "[Hγe_nums● SMI g_si↦γV''' g_si↦γV'''' Toks]" as "Sinner".
        { iExists (g_vs ++ [(None, V0')]),_,false. iFrame. iSplitR; last iSplitL.
          - iPureIntro. rewrite lookup_insert. split_and!; try done.
            + unfold not. intros H. apply (f_equal length) in H. rewrite app_length /= in H. lia.
            + intros i j Vi Vj Hi Hj LEij.
              destruct (decide (j = i)) as [->|NEQji].
              { rewrite Hi in Hj. inversion Hj. done. }
              apply lookup_lt_Some in Hj as LTj. rewrite fmap_length app_length /= in LTj.

              destruct (decide (j = length g_vs)) as [->|NEQj].
              * rewrite list_lookup_fmap lookup_app_1_eq in Hj. inversion Hj. subst Vj. clear Hj.
                rewrite list_lookup_fmap lookup_app_l in Hi; [|lia]. rewrite -list_lookup_fmap in Hi.

                have Hlast : g_vs.*2 !! (length g_vs - 1) = Some V0.
                { rewrite list_lookup_fmap -last_lookup' LASTg_vs. done. }
                transitivity V0; [|done].
                eapply (INCview i (length g_vs - 1)); try done. lia.
              * rewrite list_lookup_fmap lookup_app_l in Hi; [|lia]. rewrite -list_lookup_fmap in Hi.
                rewrite list_lookup_fmap lookup_app_l in Hj; [|lia]. rewrite -list_lookup_fmap in Hj.
                eapply (INCview i j); try done.
            + intros i j ei ej Hi Hj LEij.
              apply lookup_lt_Some in Hj as LTj. rewrite fmap_length app_length /= in LTj.
              destruct (decide (j = length g_vs)) as [->|NEQj].
              { rewrite list_lookup_fmap lookup_app_1_eq in Hj. inversion Hj. }
              rewrite list_lookup_fmap lookup_app_l in Hi; [|lia]. rewrite -list_lookup_fmap in Hi.
              rewrite list_lookup_fmap lookup_app_l in Hj; [|lia]. rewrite -list_lookup_fmap in Hj.
              eapply (INCepoch i j); try done.
            + intros i e Hi. apply lookup_lt_Some in Hi as LTi. rewrite fmap_length app_length /= in LTi.
              destruct (decide (i = length g_vs)) as [->|NEQi].
              { rewrite list_lookup_fmap lookup_app_1_eq in Hi. inversion Hi. }
              rewrite list_lookup_fmap lookup_app_l in Hi; [|lia]. rewrite -list_lookup_fmap in Hi.
              eapply UBge1; done.
          - iApply big_sepL2_adj_snoc; [done|]. iFrame "SMI".
            repeat iExists _. iSplitR; [done|]. simpl.
            iDestruct "GAS" as (fidx' hfen') "[IDXfidx' [%LE %Hlookup]]".
            repeat iExists _. iFrame "IDXfidx'". iPureIntro. split_and!; try done.
            exists g_vs. split; [done|]. lia.
          - iSplitR; [iPureIntro; lia|]. iLeft. iPureIntro. split; [|done].
            exists (length g_vs - 1). rewrite list_lookup_fmap lookup_app_l; [|lia].
            rewrite -last_lookup' LASTg_vs. done. }

        iCombine "g_si↦γV g_si↦γV'" as "g_si↦γV".
        rewrite -ghost_vars2_delete_1; [|set_solver-].
        iModIntro. iFrame. }

      iEval (rewrite !big_sepL_sep) in "H".
      iDestruct "H" as "(GEI1c₄ & SI1e & H)".
      iDestruct (big_sepL_lookup with "H") as "g_si↦γV"; [exact slist1g_si|].
      iEval (rewrite decide_True; [|done]) in "g_si↦γV".

      iAssert (GE_minus sbs γsb γV γeh γgeh γe_nums lBag ge1 slist1 sbvmap1')%I
        with "[$GEI1c₁ $GEI1c₂ $GEI1c₃ $GEI1c₄]" as "GEI1c".

      iAssert (GE_minus sbs γsb γV γeh γgeh γe_nums lBag (ge1 - 1) slist1 sbvmap1')%I
        with "[GEI1b]" as "GEI1b".
      { iDestruct "GEI1b" as "(H1 & H2 & H3 & H4)". iFrame.
        iApply (big_sepL_impl with "H4"). iModIntro.
        iIntros (si slot slist1si) "H".
        iDestruct "H" as (?) "[HγV CASE_Aflag]".
        destruct Aflag; [|iFrame "HγV CASE_Aflag"]. iFrame "HγV".

        iDestruct "CASE_Aflag" as (vs) "[[%Hslot %LASTvs] Hγe_nums●]".
        destruct (decide (slot = g_slot)) as [->|NEQ].
        { rewrite sbvmap1g_slot in Hslot. inversion Hslot. subst vs. clear Hslot.
          rewrite fmap_last LASTg_vs in LASTvs. inversion LASTvs. lia. }

        iExists vs. iFrame. iPureIntro. split; [|done].
        rewrite lookup_insert_ne; [|done]. done. }

      iAssert (GhostEpochInformations sbs γsb γV γeh γgeh γe_nums lBag ge1 slist1 sbvmap1')%I
        with "[$GEI1a $GEI1b $GEI1c $GEI1d]" as "GEI1".

      iAssert (SlotInfos γV γtok γeh γe_nums γfen slist1 sbvmap1' ge1)%I
        with "[$SI1a $SI1b $SI1c $SI1d $SI1e]" as "SI1".

      iModIntro. iFrame.
    - have EQg_ege1 : g_e = ge1 - 1 by lia. rewrite EQg_ege1.
      iDestruct "GEI1b" as "(GEI1b₁ & GEI1b₂ & GEI1b₃ & GEI1b₄)".
      iCombine "g_si↦γV g_si'↦γV g_si=g_e Toks G@V0'" as "RES".
      iDestruct (into_big_sepL slist1 g_si with "RES") as "[_ RES]".
      iCombine "GEI1b₄ SI1e RES" as "BIG".
      iEval (rewrite -!big_sepL_sep) in "BIG".

      iMod (big_sepL_bupd_res _ emp%I _
        (λ si slot, GE_minus_inner sbs γsb γV γeh γgeh γe_nums lBag (ge1 - 1) sbvmap1' si slot ∗
            SlotInfosInner γV γtok γeh γe_nums γfen sbvmap1' ge1 reclaimable1 si slot ∗
            (if decide (si = g_si)
             then
              ⎡ (⊤, {[sid g_si]}) ↦P2[γV]{1 / 2 / 2} false ⎤
             else emp))%I with "[//] BIG []") as "[_ H]".
      { iModIntro. iIntros (si slot slist1si) "_ (Ginner & Sinner & CASEres)".
        destruct (decide (si = g_si)) as [->|NEQsi]; last first.
        { iModIntro. iSplitR; [done|]. iSplitL "Ginner".
          - iApply (GE_minus_inner_update_unaffected with "Ginner").
            unfold not. intros. subst slot.
            eapply NoDup_lookup in NDslist1 as EQ; [|exact slist1g_si|exact slist1si].
            subst si. done.
          - iSplitL; [|done]. iApply (SlotInfosInner_update_unaffected with "Sinner").
            unfold not. intros. subst slot.
            eapply NoDup_lookup in NDslist1 as EQ; [|exact slist1g_si|exact slist1si].
            subst si. done. }

        rewrite slist1g_si in slist1si. inversion slist1si. subst slot. clear slist1si.
        iDestruct "CASEres" as "(g_si↦γV & g_si↦γV' & Hγe_nums● & Toks & G@V0')".
        iDestruct "Ginner" as (?) "[g_si↦γV'' CASE_Aflag]".
        iDestruct (ghost_vars2_agree with "g_si↦γV g_si↦γV''") as %<-; [set_solver-..|].
        iDestruct "CASE_Aflag" as (?) "[_ Hγe_nums●']". clear vs.

        iDestruct "Sinner" as (???) "((%sbvmap1g_slot' & %Ng_vs & %INCview & %INCepoch & %UBge1) & SMI &
          g_si↦γV''' & g_si↦γV'''' & CASE_Aflag)".
        rewrite sbvmap1g_slot in sbvmap1g_slot'. inversion sbvmap1g_slot'. subst vs. clear sbvmap1g_slot'.

        destruct Aflag; last first.
        { iCombine "g_si↦γV'''' g_si↦γV'''" as "g_si↦γV'''".
          iEval (rewrite -ghost_vars2_delete_1; [|set_solver-]) in "g_si↦γV'''".
          iDestruct (ghost_vars2_agree with "g_si↦γV g_si↦γV'''") as %EQ; [set_solver-..|]. done. }

        iDestruct "CASE_Aflag" as (ehistF fidx hfen) "(Fin & Toks' & Hγe_nums●'' & IDXfidx &
          (%LAST & -> & %hfeng_si & %EQgenhfen))".
        rewrite fmap_last LASTg_vs in LAST. inversion LAST. rename H0 into EQlenehistF. clear LAST.
        rewrite -EQlenehistF EQg_ege1.

        iAssert (⌜ g_ehistF = ehistF ⌝)%I with "[-]" as %<-.
        { iDestruct "Fin" as (Vb) "Fin".
          iDestruct (epoch_history_finalized_valid_obj_1 with "Fin eGf") as %CASE.
          iPureIntro. destruct CASE as [PRE|PRE]; [symmetry|];
            (apply prefix_length_eq; [done|]); lia. }

        iAssert (⌜ reclaimable1 ⊆ gset_to_coPset (fold_hist g_ehistF) ⌝)%I with "[-]" as %Subrec1rV.
        { iDestruct "SI1a" as (??) "[Fin' [%LElenehistF ->]]".
          rewrite -gset_to_coPset_subset.
          iAssert (⌜ take (ge1 - 2) ehistF `prefix_of` g_ehistF ⌝)%I
            with "[-]" as %?; [|iPureIntro; by apply fold_hist_prefix].

          iDestruct (epoch_history_finalized_valid_obj_1 with "Fin' eGf") as %CASE.
          destruct CASE as [PRE|PRE].
          { iPureIntro. etransitivity; [|exact PRE]. by apply prefix_take. }

          destruct PRE as [l Hl].
          apply (f_equal (take (ge1 - 2))) in Hl.
          rewrite take_app_le in Hl; [|lia].
          iPureIntro. exists (drop (ge1 - 2) g_ehistF).
          rewrite Hl take_drop. done. }

        iCombine "g_si↦γV g_si↦γV''''" as "g_si↦γV".
        iCombine "g_si↦γV g_si↦γV''" as "g_si↦γV".
        iMod (ghost_vars2_update false with "g_si↦γV") as "[g_si↦γV'' [g_si↦γV g_si↦γV'''']]".

        iCombine "Toks Toks'" as "Toks". subst rV. rewrite toks_union_1; [|set_solver-].
        rewrite (_: (⊤ ∖ gset_to_coPset (fold_hist g_ehistF) ∪ gset_to_coPset (fold_hist g_ehistF) ∖ reclaimable1)
                  = ⊤ ∖ reclaimable1); last first.
        { clear -Subrec1rV. unfold_leibniz. apply set_equiv. intros x. split; intros; [set_solver|].
          destruct (decide (x ∈ gset_to_coPset (fold_hist g_ehistF))); set_solver. }

        iAssert (GE_minus_inner sbs γsb γV γeh γgeh γe_nums lBag (ge1 - 1) sbvmap1' g_si g_slot)%I
          with "[g_si↦γV'' G@V0']" as "Ginner".
        { repeat iExists _. iFrame. iExists V0'. iFrame. iRight. iExists _. iSplit.
          { iDestruct (view_at_intro with "SeenSlot") as (Vb) "[_ SeenSlot']". iFrame "SeenSlot'". }
          iPureIntro. exists (length g_vs - 1).
          rewrite (_: S (length g_vs - 1) = length g_vs); [|lia].
          rewrite lookup_app_1_eq. split; [|done].
          rewrite list_lookup_fmap lookup_app_l; [|lia].
          rewrite -last_lookup' LASTg_vs EQg_ege1. done. }

        iCombine "Hγe_nums● Hγe_nums●''" as "Hγe_nums●".
        iCombine "Hγe_nums● Hγe_nums●'" as "Hγe_nums●".
        iAssert (SlotInfosInner γV γtok γeh γe_nums γfen sbvmap1' ge1 reclaimable1 g_si g_slot)%I
          with "[Hγe_nums● SMI g_si↦γV''' g_si↦γV'''' Toks]" as "Sinner".
        { iExists (g_vs ++ [(None, V0')]),_,false. iFrame. iSplitR; last iSplitL.
          - iPureIntro. rewrite lookup_insert. split_and!; try done.
            + unfold not. intros H. apply (f_equal length) in H. rewrite app_length /= in H. lia.
            + intros i j Vi Vj Hi Hj LEij.
              destruct (decide (j = i)) as [->|NEQji].
              { rewrite Hi in Hj. inversion Hj. done. }
              apply lookup_lt_Some in Hj as LTj. rewrite fmap_length app_length /= in LTj.

              destruct (decide (j = length g_vs)) as [->|NEQj].
              * rewrite list_lookup_fmap lookup_app_1_eq in Hj. inversion Hj. subst Vj. clear Hj.
                rewrite list_lookup_fmap lookup_app_l in Hi; [|lia]. rewrite -list_lookup_fmap in Hi.

                have Hlast : g_vs.*2 !! (length g_vs - 1) = Some V0.
                { rewrite list_lookup_fmap -last_lookup' LASTg_vs. done. }
                transitivity V0; [|done].
                eapply (INCview i (length g_vs - 1)); try done. lia.
              * rewrite list_lookup_fmap lookup_app_l in Hi; [|lia]. rewrite -list_lookup_fmap in Hi.
                rewrite list_lookup_fmap lookup_app_l in Hj; [|lia]. rewrite -list_lookup_fmap in Hj.
                eapply (INCview i j); try done.
            + intros i j ei ej Hi Hj LEij.
              apply lookup_lt_Some in Hj as LTj. rewrite fmap_length app_length /= in LTj.
              destruct (decide (j = length g_vs)) as [->|NEQj].
              { rewrite list_lookup_fmap lookup_app_1_eq in Hj. inversion Hj. }
              rewrite list_lookup_fmap lookup_app_l in Hi; [|lia]. rewrite -list_lookup_fmap in Hi.
              rewrite list_lookup_fmap lookup_app_l in Hj; [|lia]. rewrite -list_lookup_fmap in Hj.
              eapply (INCepoch i j); try done.
            + intros i e Hi. apply lookup_lt_Some in Hi as LTi. rewrite fmap_length app_length /= in LTi.
              destruct (decide (i = length g_vs)) as [->|NEQi].
              { rewrite list_lookup_fmap lookup_app_1_eq in Hi. inversion Hi. }
              rewrite list_lookup_fmap lookup_app_l in Hi; [|lia]. rewrite -list_lookup_fmap in Hi.
              eapply UBge1; done.
          - iApply big_sepL2_adj_snoc; [done|]. iFrame "SMI".
            repeat iExists _. iSplitR; [done|]. simpl.
            iDestruct "GAS" as (fidx' hfen') "[IDXfidx' [%LE %Hlookup]]".
            repeat iExists _. iFrame "IDXfidx'". iPureIntro. rewrite EQg_ege1.
            split_and!; try done. exists g_vs. split; [done|]. lia.
          - iSplitR; [iPureIntro; lia|]. iRight. iRight. done. }

        iCombine "g_si↦γV g_si↦γV'" as "g_si↦γV".
        rewrite -ghost_vars2_delete_1; [|set_solver-].
        iModIntro. iFrame. }

      iEval (rewrite !big_sepL_sep) in "H".
      iDestruct "H" as "(GEI1b₄ & SI1e & H)".
      iDestruct (big_sepL_lookup with "H") as "g_si↦γV"; [exact slist1g_si|].
      iEval (rewrite decide_True; [|done]) in "g_si↦γV".

      iAssert (GE_minus sbs γsb γV γeh γgeh γe_nums lBag (ge1 - 1) slist1 sbvmap1')%I
        with "[$GEI1b₁ $GEI1b₂ $GEI1b₃ $GEI1b₄]" as "GEI1b".

      iAssert (GE_minus sbs γsb γV γeh γgeh γe_nums lBag ge1 slist1 sbvmap1')%I
        with "[GEI1c]" as "GEI1c".
      { iDestruct "GEI1c" as "(H1 & H2 & H3 & H4)". iFrame.
        iApply (big_sepL_impl with "H4"). iModIntro.
        iIntros (si slot slist1si) "H".
        iDestruct "H" as (?) "[HγV CASE_Aflag]".
        destruct Aflag; [|iFrame "HγV CASE_Aflag"]. iFrame "HγV".

        iDestruct "CASE_Aflag" as (vs) "[[%Hslot %LASTvs] Hγe_nums●]".
        destruct (decide (slot = g_slot)) as [->|NEQ].
        { rewrite sbvmap1g_slot in Hslot. inversion Hslot. subst vs. clear Hslot.
          rewrite fmap_last LASTg_vs in LASTvs. inversion LASTvs. lia. }

        iExists vs. iFrame. iPureIntro. split; [|done].
        rewrite lookup_insert_ne; [|done]. done. }

      iAssert (GhostEpochInformations sbs γsb γV γeh γgeh γe_nums lBag ge1 slist1 sbvmap1')%I
        with "[$GEI1a $GEI1b $GEI1c $GEI1d]" as "GEI1".

      iAssert (SlotInfos γV γtok γeh γe_nums γfen slist1 sbvmap1' ge1)%I
        with "[$SI1a $SI1b $SI1c $SI1d $SI1e]" as "SI1".

      iModIntro. iFrame. }

  (* Close the invariant *)
  iModIntro. iSplitL "Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
    Hγav●1 Hγfen●1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1".
  { repeat iExists _. iFrame "Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
      Hγav●1 Hγfen●1 ARE1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1".
    iFrame "HFR1 HFMono1 SRI@Vbrcu GEMI1". iPureIntro. split_and!; try done. }

  iIntros "_". wp_seq.

  (* Deallocate the guard's internal fields *)
  wp_apply (new_delete.wp_delete _ _ _ _ [ #g_slot; #d] with "[g↦ g₁↦ †g]"); [solve_ndisj|simpl;lia|..].
  { simpl. iSplitR "†g"; [|by iLeft].
    rewrite shift_0 own_loc_na_vec_cons own_loc_na_vec_singleton. iFrame. }

  iApply "HΦ".
Qed.

End rcu_guard_drop.
