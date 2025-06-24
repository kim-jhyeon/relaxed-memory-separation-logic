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

Section rcu_guard_acc.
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

Lemma Guard_acc :
  Guard_acc' N (BaseGuard N sbs rls) (BaseGuardedBlockInfo N).
Proof.
  rewrite /Guard_acc'. intros. rename H into SubN. rename E into Ec.
  Local Opaque BaseGuardedBlockInfo.
  iIntros "#GBI G".
  Local Transparent BaseGuardedBlockInfo.

  iDestruct "G" as (??????????????????? g_slot g_si g_vs g_e g_ehistF g_gehistF)
    "(%Hγd & #D & g↦ & g₁↦ & †g & Slot & #⊒g_vs & #⊒g_vs_last & #GAS & %LASTg_vs & g_si=g_e & H)".
  iDestruct "H" as "(g_si↦γV & g_si'↦γV & eG & geG & #eGf & %EQrV & #geGf & H)".
  iDestruct "H" as "([%EQg_e %EQlen_g_gehistF] & BIGrV & Hγg & %DISJ_G_rV & Toks & Protected_G)".
  iPoseProof "D" as (?) "[⊒Vbrcu Inv]".

  iDestruct "GBI" as "[BI l↪γg]".
  iDestruct "BI" as (?????????????????????) "(%Hγd' & a↪γinfo & _ & Ex_a & CI_a)".
  smr.helpers.encode.encode_agree Hγd.

  iDestruct (ghost_map_lookup with "Hγg l↪γg") as %Gl.
  iDestruct (big_sepM_lookup_acc with "Protected_G") as "[H Protected_G]"; [exact Gl|].
  iDestruct "H" as "[_ Protected]".
  iDestruct "Protected" as (???) "(a↪γinfo' & l↪γptrs & dtok_a & _)".
  iDestruct (ghost_map_elem_agree with "a↪γinfo a↪γinfo'") as %EQ.
  inversion EQ. subst size_a γc_a0 Vi_a0. clear EQ. iClear "a↪γinfo'".

  (* Inv access to record release view after guard access *)
  Local Opaque RcuDomainInternal.
  iInv "Inv" as "H" "Inv_close".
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

  (* Access the cancellable invariant to get the resource *)
  iMod (dvcinv_acc with "CI_a dtok_a") as "H"; [solve_ndisj|].
  iDestruct "H" as (V) "(Res & dtok_a & CI_close)".
  iExists V. iFrame "Res".

  (* Now get the resource from user and close the two invariants *)
  iApply fupd_mask_intro; [solve_ndisj|]. iIntros "Close Res". iMod "Close" as "_".

  iDestruct (coP_ghost_map_lookup with "Hγptrs●1 l↪γptrs") as %ptrs1l.
  iDestruct (big_sepM_delete with "API1") as "[H API1]"; [exact ptrs1l|].
  iDestruct "H" as (??? E_a1 ev_init1) "(>a↪γinfo' & >†l & >Hγc_a●1 & #BIG✓γgeh_E_a1 & #INITa@Vi_a & COND_E_a1)".
  iDestruct (ghost_map_elem_agree with "a↪γinfo a↪γinfo'") as %EQ.
  inversion EQ. subst size_a γc_a0 Vi_a0. clear EQ. iClear "a↪γinfo'".

  set ev1 := fresh (({[ev_init1]} ∪ E_a1) ∪ (fold_hist gehist1)).
  have ev1_fresh : ev1 ∉ (({[ev_init1]} ∪ E_a1) ∪ (fold_hist gehist1)) by apply is_fresh.
  iMod ("CI_close" $! ({[ev_init1]} ∪ E_a1) ev1 with "[] Res Hγc_a●1") as "H"; [iPureIntro; set_solver +ev1_fresh|].
  iDestruct "H" as "[Hγc_a●1 #⊒acq_ev1]".

  (* Register this event into epoch history *)
  iDestruct (slot_infos_mono_nats_auth_lb with "SI1 g_si=g_e") as %Le_pge1_g_e.
  iDestruct (epoch_history_guard_epoch_valid with "Hγgeh●1 geG") as %Le_g_e_gehist1.
  iMod (epoch_history_register_event _ _ _ _ ev1 with "Hγgeh●1 geG ⊒acq_ev1") as "H".
  { lia. } { set_solver +ev1_fresh. }
  iDestruct "H" as "(Hγgeh●1 & geG & #ev1✓γgeh)".

  (* If this node is retired at epoch `e`, then `g_e` can be at most `e + 1`
     where `g_e` is current guard's epoch *)
  iAssert (⌜ ∀ e Ie, ehist1 !! e = Some Ie → a ∈ Ie → g_e ≤ e + 1 ⌝)%I
    with "[-]" as %COND_g_e_retired.
  { iIntros (e Ie ehist1e aIe).
    apply lookup_lt_Some in ehist1e as LTe.
    destruct (le_lt_dec g_e (e + 1)) as [LE|LT]; [done|]. iExFalso.
    have LTe' : e < ge1 - 1 by lia.

    (* Derive contradiction by showing that guard does not protect finalized nodes *)
    iAssert (⌜ a ∈ rV ⌝)%I with "[-]" as %arV.
    { iDestruct (epoch_history_finalized_prefix with "Hγeh●1 eGf") as %PRE.
      have ehist1e' : take (length ehist1 - 2) ehist1 !! e = Some Ie.
      { rewrite lookup_take_Some. split; [done|]. lia. }
      have g_ehistFe : g_ehistF !! e = Some Ie.
      { eapply (prefix_lookup_inv _ (take (length ehist1 - 2) ehist1)); try done.
        rewrite lookup_lt_is_Some. lia. }

      iPureIntro. rewrite EQrV elem_of_fold_hist.
      exists e,Ie. done. }

    have aG : a ∈ range G by rewrite range_correct; eexists.
    set_solver +DISJ_G_rV arV aG. }

  (* Re-establish `AlivePtrsInfo` invariant before closing the invariant *)
  iAssert (▷ AlivePtrsInfo N γtok γinfo γptrs γgeh γav ptrs1 ehist1 (alter (union {[ev1]}) g_e gehist1))%I
    with "[API1 †l Hγc_a●1 COND_E_a1]" as "API1".
  { iNext. rewrite -{2}(insert_delete ptrs1 l a); [|done].
    iApply big_sepM_insert; [by rewrite lookup_delete|]. iSplitR "API1".
    - rewrite (_: {[ev_init1]} ∪ E_a1 ∪ {[ev1]} = {[ev_init1]} ∪ (E_a1 ∪ {[ev1]})); [|set_solver-].
      repeat iExists _. iFrame "a↪γinfo †l Hγc_a●1 INITa@Vi_a".
      rewrite big_sepS_union; [|set_solver +ev1_fresh]. rewrite big_sepS_singleton. iFrame "BIG✓γgeh_E_a1 ev1✓γgeh".
      iDestruct "COND_E_a1" as "[COND|COND]"; [by iLeft|]. iRight.
      iDestruct "COND" as (e Ie Vb) "[a↪γav (%LeVi_aVb & %ehist1e & %aIe & %Sub)]".
      iExists e,Ie,Vb. iFrame "a↪γav". iPureIntro. split_and!; try done.
      rewrite union_subseteq. split.
      + specialize (fold_hist_insert_prefix gehist1 (e + 2) g_e ev1) as Sub'.
        set_solver +Sub Sub'.
      + rewrite -elem_of_subseteq_singleton elem_of_fold_hist.
        have [Ie' HIe'] : is_Some (gehist1 !! g_e).
        { rewrite lookup_lt_is_Some. lia. }
        exists g_e,({[ev1]} ∪ Ie'). split; [|set_solver-].
        eapply COND_g_e_retired in ehist1e as LEg_e_Se; [|done].
        rewrite lookup_take_Some. split; [|lia].
        rewrite list_lookup_alter HIe' /=. done.
    - iApply (big_sepM_impl with "API1"). iModIntro.
      iIntros (l' a' Hl') "H".
      iDestruct "H" as (?????) "(H1 & H2 & H3 & H4 & H5 & CASE)".
      repeat iExists _. iFrame "H1 H2 H3 H4 H5".
      iDestruct "CASE" as "[COND|COND]"; [by iLeft|]. iRight.
      iDestruct "COND" as (e Ie Vb) "[$ (%Le & %ehist1e & %aIe & %Sub)]".
      iExists e,Ie. iPureIntro. split_and!; try done.
      specialize (fold_hist_insert_prefix gehist1 (e + 2) g_e ev1) as Sub'.
      set_solver +Sub Sub'. }

  (* Close the invariant *)
  iMod ("Inv_close" with "[Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
    Hγav●1 Hγfen●1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1]") as "_".
  { iNext. repeat iExists _. iFrame "Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
      Hγav●1 Hγfen●1 ARE1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1".
    iFrame"HFR1 HFMono1 SRI@Vbrcu GEMI1". iPureIntro. split_and!; try done.
    rewrite alter_length. done. }

  iModIntro.
  iDestruct ("Protected_G" with "[l↪γptrs dtok_a]") as "Protected_G".
  { iFrame "l↪γg l↪γptrs". repeat iExists _. iFrame "a↪γinfo dtok_a Ex_a". }

  repeat iExists _. iSplitR; [done|]. iFrame "⊒g_vs_last".
  iFrame "∗#". iPureIntro. split_and!; try done.
Qed.

End rcu_guard_acc.
