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

Section rcu_rcu_domain_register.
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

Lemma RcuDomain_register :
  RcuDomain_register' N (RcuDomain N sbs rls) (BlockInfo N) RetirePerm RcuAuth.
Proof.
  rewrite /RcuDomain_register'. intros. rename H into SubN.
  iIntros "#D R● †l Res".
  iPoseProof "D" as (?) "[⊒Vbrcu Inv]".
  iDestruct "R●" as (??????????????????? info1) "(%Hγd & Hγinfo●1 & Hγrs●1)".

  (* `a`: fresh new allocation ID for this memory location *)
  set a := fresh (dom info1 ∪ A).
  have aNIN : a ∉ dom info1 ∪ A by apply is_fresh.
  iMod (fupd_mask_subseteq E') as "fupd"; [solve_ndisj|].
  iMod ("Res" $! a with "[]") as "[Res Rest]"; [iPureIntro; set_solver +aNIN|].
  iMod "fupd" as "_".

  (* Inv access to register this new allocation ID into the main invariant *)
  Local Opaque RcuDomainInternal.
  iInv "Inv" as "H" "Inv_close".
  Local Transparent RcuDomainInternal.
  iDestruct "H" as (?????????????????? info1' ptrs1 sbvmap1 slist1 rL1 ehist1
    gehist1 MaV1 Hfen1 Eg1 omog1 mog1 Vbg1) "H".
  iDestruct "H" as "(>%Hγd' & >Hγinfo●1' & >Hγptrs●1 & >Hγeh●1 & H)".
  iDestruct "H" as "(>Hγgeh●1 & >%EQlengehist1 & >Hγrs●1' & >Hγav●1 & >%EQdomMaV1 & #ARE1 & >Hγsb●1 & H)".
  iDestruct "H" as "(>Hγrl●1 & (>Hγfen●1 & >#HFMono1 & #HFR1) & >GEI1 & >SI1 & >UF1 & >%Subehist1info1 & H)".
  iDestruct "H" as "(>[%VALlenehist1 %EQlenomog1] & >Hγge●1 & >d₂↦ & >#GEMI1 & >d↦ & >d₁↦ & >#SRI@Vbrcu & H)".
  iDestruct "H" as "(API1 & >RecInfo1 & BIG_rL1 & >%COND_info1_ptrs1)".
  smr.helpers.encode.encode_agree Hγd.
  set R1 := fold_hist ehist1.
  set ge1 := length ehist1 - 1.

  iDestruct (ghost_map_auth_agree with "Hγinfo●1 Hγinfo●1'") as %<-.
  iDestruct (ghost_var_agree with "Hγrs●1 Hγrs●1'") as %->.

  (* Allocate cancellable invariant protecting the user-provided resource *)
  iMod (dvcinv_alloc (resN (rcu_ptrN N) l a)) as (γc_a) "H".
  set ev := fresh (fold_hist gehist1).
  have evNIN : ev ∉ fold_hist gehist1 by apply is_fresh.
  iMod ("H" $! _ ev with "Res") as "(#CI_a & dtok & Hγc_a● & #⊒ev)".

  (* Prove that all previous allocation IDs for this memory location `l` have been deallocated *)
  destruct (decide (l ∈ dom ptrs1)) as [lIN|lNIN].
  { (* `l ∈ dom ptrs1`: current allocation ID for `l` is not deallocated yet *)
    (* Derive contradiction using uniqueness of ⎡ †l ... ⎤ *)
    rewrite elem_of_dom in lIN. destruct lIN as [a' Hl].
    iEval (rewrite /AlivePtrsInfo big_sepM_lookup; [|exact Hl]) in "API1".
    iDestruct "API1" as (?????) "(_ & >†l' & _)".
    by iDestruct (hist_freeable_valid with "†l †l'") as %?. }

  (* Register this node in our ghost states *)
  iMod (coP_ghost_map_insert l a with "Hγptrs●1") as "[Hγptrs●1 l↪γptrs]".
  { rewrite -not_elem_of_dom. done. }
  rewrite (top_complement_singleton rsid).
  rewrite coP_ghost_map_elem_fractional; last first.
  { rewrite -coPneset_disj_elem_of. set_solver. }
  rewrite dvcinv_tok_fractional; last first.
  { rewrite -coPneset_disj_elem_of. set_solver. }
  iDestruct "l↪γptrs" as "[l↪γptrs l↪γptrs']".
  iDestruct "dtok" as "[dtok dtok']".

  iAssert (|==> Exchanges' γtok γptrs l a γc_a)%I with "[dtok' l↪γptrs']" as ">Ex_a'".
  { iRight. iLeft. iExists ∅. rewrite union_empty_l_L. rewrite set_map_empty. iFrame.
    rewrite gset_to_coPset_empty. iMod token2_get_empty_2 as "H". iModIntro. iFrame "H". }
  (* Make [Exchanges] *)
  iMod (inv_alloc (exchN (rcu_xchgN N) l a) _ (Exchanges' _ _ _ _ _) with "Ex_a'") as "#Ex_a".

  iCombine "Ex_a CI_a ⊒ev" as "INITa".
  iDestruct (view_at_intro with "INITa") as (Vi_a) "[⊒Vi_a INITa@Vi_a]".

  iCombine "Hγinfo●1 Hγinfo●1'" as "Hγinfo●1".
  iMod (ghost_map_insert_persist a (l, ty.(ty_size), γc_a, Vi_a) with "Hγinfo●1")
    as "[[Hγinfo●1 Hγinfo●1'] #a↪γinfo]".
  { rewrite -not_elem_of_dom. set_solver +aNIN. }

  (* Prepare to close the invariant *)
  set info1' := <[a:=(l, ty.(ty_size), γc_a, Vi_a)]> info1.
  set ptrs1' := <[l:=a]> ptrs1.

  (* Re-establish `UnlinkFlags` resource and take out ⎡ a ↦p[γU]{1/2} false ⎤ that says `a` is not retired yet *)
  iAssert (UnlinkFlags γU info1' ehist1 ∗ ⎡ a ↦p[γU]{1/2} false ⎤)%I with "[UF1]" as "[UF1 a↪γU]".
  { iDestruct "UF1" as "[HγU BIG]".
    rewrite (_: ⊤ ∖ gset_to_coPset (dom info1)
              = ⊤ ∖ gset_to_coPset (dom info1') ∪ {[a]}); last first.
    { rewrite dom_insert_L gset_to_coPset_union gset_to_coPset_singleton.
      rewrite (_: {[a]} ∪ gset_to_coPset (dom info1) = gset_to_coPset (dom info1) ∪ {[a]}); [|set_solver-].
      rewrite -difference_difference_l_L diff_join_again; [done|].
      have NIN : a ∉ gset_to_coPset (dom info1); [|set_solver +NIN].
      rewrite not_elem_of_gset_to_coPset. set_solver +aNIN. }

    rewrite ghost_vars_insert; last first.
    { rewrite dom_insert_L gset_to_coPset_union gset_to_coPset_singleton. set_solver-. }
    iDestruct "HγU" as "[$ [HγU $]]".
    iApply big_sepM_insert; [by rewrite -not_elem_of_dom; set_solver +aNIN|]. iFrame "BIG".
    iExists _. iFrame "HγU". iPureIntro. set_solver +aNIN Subehist1info1. }

  (* Re-establish `AlivePtrsInfo` invariant *)
  iAssert (▷ AlivePtrsInfo N γtok γinfo γptrs γgeh γav ptrs1' ehist1 gehist1)%I
    with "[API1 †l Hγc_a●]" as "API1".
  { iNext. iApply big_sepM_insert; [by rewrite -not_elem_of_dom|]. iFrame "API1".
    iExists _,_,_,∅,ev. rewrite union_empty_r_L big_sepS_empty.
    iFrame "a↪γinfo INITa@Vi_a †l Hγc_a●". iSplitR; [done|]. iLeft.
    iPureIntro. set_solver +aNIN Subehist1info1. }

  (* Re-establish `ReclaimInfo` and take out ⎡ a ↦p[γR]{1/2} false ⎤ that says `a` is not reclaimed yet *)
  iAssert (ReclaimInfo γR γtok γeh info1' ge1 ∗ ⎡ a ↦p[γR]{1/2} false ⎤)%I
    with "[RecInfo1]" as "[RecInfo1 a↪γR]".
  { iDestruct "RecInfo1" as (reclaimable1 reclaimed1) "(H1 & H2 & HγR & HγR' & H3)".
    iFrame "H1 H2 H3".

    rewrite (_: ⊤ ∖ gset_to_coPset (dom info1) = ⊤ ∖ gset_to_coPset (dom info1') ∪ {[a]}); last first.
    { rewrite dom_insert_L gset_to_coPset_union gset_to_coPset_singleton.
      rewrite (_: {[a]} ∪ gset_to_coPset (dom info1) = gset_to_coPset (dom info1) ∪ {[a]}); [|set_solver-].
      rewrite -difference_difference_l_L diff_join_again; [done|].
      have NIN : a ∉ gset_to_coPset (dom info1); [|set_solver +NIN].
      rewrite not_elem_of_gset_to_coPset. set_solver +aNIN. }

    rewrite ghost_vars_insert; last first.
    { rewrite dom_insert_L gset_to_coPset_union gset_to_coPset_singleton. set_solver-. }
    iDestruct "HγR'" as "[$ [HγR' $]]".

    rewrite dom_insert_L difference_union_distr_l_L.
    destruct (decide (a ∈ reclaimed1)) as [aINreclaimed1|aNINreclaimed1].
    { rewrite (_: {[a]} ∖ reclaimed1 ∪ dom info1 ∖ reclaimed1 = dom info1 ∖ reclaimed1);
        [|set_solver +aINreclaimed1]. iFrame "HγR". }

    rewrite (_: {[a]} ∖ reclaimed1 ∪ dom info1 ∖ reclaimed1 = dom info1 ∖ reclaimed1 ∪ {[a]});
      [|set_solver +aNINreclaimed1].
    rewrite gset_to_coPset_union gset_to_coPset_singleton.
    rewrite ghost_vars_insert; last first.
    { rewrite not_elem_of_gset_to_coPset. set_solver. }
    iFrame. }

  (* Close the invariant *)
  iMod ("Inv_close" with "[Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
    Hγav●1 Hγfen●1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1]") as "_".
  { repeat iExists _. iFrame "Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
      Hγav●1 Hγfen●1 ARE1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1".
    iFrame "HFR1 HFMono1 SRI@Vbrcu GEMI1". iPureIntro. split_and!; try done.
    - rewrite dom_insert_L. set_solver +Subehist1info1.
    - intros a' l' a'NIN COND.
      destruct (decide (a' = a)) as [->|NEQa'].
      + destruct COND as (x & Ha & EQ).
        rewrite lookup_insert in Ha. inversion Ha. subst x. clear Ha. subst l'.
        rewrite lookup_insert. done.
      + have H : ptrs1 !! l' = Some a'.
        { apply COND_info1_ptrs1; [done|].
          destruct COND as (x & Ha & EQ).
          rewrite lookup_insert_ne in Ha; [|done]. eexists. done. }

        rewrite lookup_insert_ne; [done|]. unfold not. intros. subst l'.
        apply lNIN. rewrite elem_of_dom H. done. }

  iModIntro. iExists a. iFrame "Rest". iSplitR; [iPureIntro; set_solver +aNIN|].
  iSplitL "Hγrs●1' Hγinfo●1'"; last iSplitR.
  - repeat iExists _. iFrame. iPureIntro. done.
  - repeat iExists _. iFrame "#". iPureIntro. done.
  - repeat iExists _. iSplitR; [done|]. iFrame "∗#".
Qed.

End rcu_rcu_domain_register.
