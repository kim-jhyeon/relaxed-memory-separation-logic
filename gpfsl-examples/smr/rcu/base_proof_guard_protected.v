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

Section rcu_guard_protected.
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

Lemma Guard_protected :
  Guard_protected' N (BlockInfo N) (BaseGuard N sbs rls) (BaseGuardedBlockInfo N).
Proof.
  rewrite /Guard_protected'. intros. rename H into SubN. rename H0 into aNINrV.
  Local Opaque BlockInfo.
  iIntros "G #BI".
  Local Transparent BlockInfo.

  iDestruct "G" as (??????????????????? g_slot g_si g_vs g_e g_ehistF g_gehistF)
    "(%Hγd & #D & g↦ & g₁↦ & †g & Slot & #⊒g_vs & #⊒g_vs_last & #GAS & %LASTg_vs & g_si=g_e & H)".
  iDestruct "H" as "(g_si↦γV & g_si'↦γV & eG & geG & #eGf & %EQrV & #geGf & H)".
  iDestruct "H" as "([%EQg_e %EQlen_g_gehistF] & BIGrV & Hγg & %DISJ_G_rV & Toks & Protected_G)".

  (* Case analysis: Is `a` already protected by the guard? *)
  destruct (decide (a ∈ range G)) as [aING|aNING].
  { (* `a` is already protected by the guard. We don't need to do any ghost update *)
    rewrite range_correct in aING. destruct aING as [l' Gl'].

    iAssert (⌜ l' = l ⌝)%I with "[-]" as %->.
    { iDestruct (big_sepM_lookup with "Protected_G") as "H"; [exact Gl'|].
      iDestruct "H" as "[_ (%&%&%& a↪γinfo & _)]".
      iDestruct "BI" as (?????????????????????) "(%Hγd' & a↪γinfo' & _)".
      smr.helpers.encode.encode_agree Hγd.
      iDestruct (ghost_map_elem_agree with "a↪γinfo a↪γinfo'") as %EQ. inversion EQ. done. }

    rewrite (_: <[l := a]> G = G); last first.
    { rewrite -insert_delete_insert -{2}(insert_delete G l a); [|done]. done. }

    iAssert (BaseGuardedBlockInfo N γd γg l a ty)%I with "[-]" as "#GBI".
    { iDestruct (big_sepM_lookup with "Protected_G") as "[H _]"; [exact Gl'|].
      iFrame "H BI". }

    iModIntro. iFrame "GBI". iSplitL; [|done].
    repeat iExists _. iSplitR; [done|]. iFrame. iFrame "D ⊒g_vs ⊒g_vs_last GAS eGf geGf".
    iPureIntro. done. }

  (* `a` is not protected yet *)
  iPoseProof "D" as (?) "[⊒Vbrcu Inv]".

  (* Inv access *)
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

  iDestruct (slot_infos_mono_nats_auth_lb with "SI1 g_si=g_e") as %LEpge1g_e.

  (* Prove that `a` is the only alive allocation ID for `l` so that we can know that `l` is not in `G` *)
  iAssert (⌜ l ∉ dom G ⌝)%I with "[-]" as %lNING.
  { iIntros (lIN). rewrite elem_of_dom in lIN. destruct lIN as [a' Gl].
    iDestruct (big_sepM_lookup with "Protected_G") as "H"; [exact Gl|].
    iDestruct "H" as "[_ (%&%&%& a'↪γinfo & l↪γptrs & _)]".
    iDestruct (coP_ghost_map_lookup with "Hγptrs●1 l↪γptrs") as %ptrs1l.
    iDestruct "BI" as (?????????????????????) "(%Hγd' & a↪γinfo & _)".
    smr.helpers.encode.encode_agree Hγd.
    iDestruct (ghost_map_lookup with "Hγinfo●1 a↪γinfo") as %info1a.

    iDestruct (epoch_history_finalized_prefix with "Hγeh●1 eGf") as %PREehist.
    have ptrs1l' : ptrs1 !! l = Some a.
    { apply COND_info1_ptrs1; last first.
      { eexists. split; [done|]. done. }
      unfold not. intros IN.
      rewrite elem_of_fold_hist in IN.
      destruct IN as (e & Ie & HIe & IN).
      rewrite lookup_take_Some in HIe. destruct HIe as [HIe LTe].

      have HIe' : g_ehistF !! e = Some Ie.
      { eapply prefix_lookup_inv; [..|exact PREehist].
        - rewrite lookup_take_Some. split; [done|]. lia.
        - apply prefix_length in PREehist as LE.
          rewrite take_length Nat.min_l in LE; [|lia].
          rewrite lookup_lt_is_Some. lia. }

      apply aNINrV. rewrite EQrV elem_of_fold_hist.
      exists e,Ie. done. }

    rewrite ptrs1l in ptrs1l'. inversion ptrs1l'. subst a'.
    exfalso. apply aNING. rewrite range_correct. exists l. done. }

  (* Close the invariant *)
  iMod ("Inv_close" with "[Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
    Hγav●1 Hγfen●1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1]") as "_".
  { iNext. repeat iExists _. iFrame "Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
      Hγav●1 Hγfen●1 ARE1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1".
    iFrame "HFR1 HFMono1 SRI@Vbrcu GEMI1". iPureIntro. split_and!; try done. }

  (* Remember that `l := a` is protected by the guard by adding this relation into the guard *)
  iMod (ghost_map_insert_persist l a with "Hγg") as "[Hγg #l↪γg]".
  { rewrite -not_elem_of_dom. done. }

  have aNINrV' : a ∉ gset_to_coPset rV by rewrite not_elem_of_gset_to_coPset.
  have aNING' : a ∉ gset_to_coPset (range G) by rewrite not_elem_of_gset_to_coPset.
  iDestruct (toks_delete_1 _ _ _ {[a]} with "Toks") as "[Toks Tok]".
  { set_solver +aNINrV' aNING'. }

  rewrite (_: ⊤ ∖ gset_to_coPset rV ∖ gset_to_coPset (range G) ∖ {[a]}
            = ⊤ ∖ gset_to_coPset rV ∖ gset_to_coPset (range (<[l:=a]> G))); last first.
  { rewrite range_insert; [|by rewrite -not_elem_of_dom].
    rewrite gset_to_coPset_union gset_to_coPset_singleton.
    set_solver +aNINrV' aNING'. }

  (* Use `Exchanges` mechanism to get access permission to the cancellable invariant
     for this allocation ID `a` *)
  iPoseProof "BI" as (?????????????????????) "(%Hγd' & a↪γinfo & _ & #Ex & #CI)".
  smr.helpers.encode.encode_agree Hγd.
  iMod (exchange_get_ptr with "Ex Tok") as "[l↪γptrs dtok]"; [solve_ndisj|].

  iAssert (Protected N γtok γinfo γptrs g_si a l)%I with "[l↪γptrs dtok]" as "P".
  { repeat iExists _. iFrame. iFrame "a↪γinfo Ex". }
  iAssert (BaseGuardedBlockInfo N γd γg l a ty)%I with "[$l↪γg $BI]" as "#GBI".

  iModIntro. iFrame "GBI". iSplitL; last first.
  { iPureIntro. intros H. exfalso. apply lNING. rewrite elem_of_dom. done. }

  repeat iExists _. iSplitR; [done|]. iFrame "D". iFrame. iClear "⊒Vbrcu". iFrame "#".
  rewrite big_sepM_insert; [|by rewrite -not_elem_of_dom]. iFrame "Protected_G P l↪γg".
  iPureIntro. split_and!; try done.
  rewrite range_insert; [|by rewrite -not_elem_of_dom].
  set_solver +DISJ_G_rV aNINrV.
Qed.

End rcu_guard_protected.
