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

Section rcu_retire.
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

Lemma rcu_domain_retire_spec :
  guard_new_spec' N code.rcu_guard_new (RcuDomain N sbs rls) (BaseInactive N sbs rls) →
  guard_activate_spec' N code.rcu_guard_activate (BaseInactive N sbs rls) (BaseGuard N sbs rls) →
  guard_drop_spec' N code.rcu_guard_drop (BaseGuard N sbs rls) →
  rcu_domain_retire_spec' N code.rcu_domain_retire
    (RcuDomain N sbs rls) (BlockInfo N) RetirePerm RcuAuth SeenRetired RetiredInfo.
Proof.
  intros guard_new_spec guard_activate_spec guard_drop_spec.
  rewrite /rcu_domain_retire_spec'. intros. subst sz.
  Local Opaque BlockInfo.
  iIntros "#D #BI Perm P Res" (Φ) "AU".
  Local Transparent BlockInfo.

  wp_lam. wp_apply (guard_new_spec with "D [//]").
  iIntros (g) "G". wp_let.

  wp_apply (guard_activate_spec with "[$G]").
  iIntros (γg rV) "G".

  wp_seq. wp_pure _ credit:"£". rewrite -[Z.to_nat 1]/(1%nat).
  iPoseProof "D" as (?) "[⊒Vbrcu Inv]".

  (* Inv access 1: take a fraction of the retired list field. The non-atomic
     read that uses it happens after the invariant is closed. *)
  iApply fupd_wp.
  Local Opaque RcuDomainInternal.
  iInv "Inv" as "H" "Inv_close".
  Local Transparent RcuDomainInternal.
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?????????????????? info1 ptrs1 sbvmap1 slist1 rL1 ehist1
    gehist1 MaV1 Hfen1 Eg1 omog1 mog1 Vbg1) "H".
  iDestruct "H" as "(%Hγd & Hγinfo●1 & Hγptrs●1 & Hγeh●1 & H)".
  iDestruct "H" as "(Hγgeh●1 & %EQlengehist1 & Hγrs●1 & Hγav●1 & %EQdomMaV1 & #ARE1 & Hγsb●1 & H)".
  iDestruct "H" as "(Hγrl●1 & (Hγfen●1 & #HFMono1 & #HFR1) & GEI1 & SI1 & UF1 & %Subehist1info1 & H)".
  iDestruct "H" as "([%VALlenehist1 %EQlenomog1] & Hγge●1 & d₂↦ & #GEMI1 & d↦ & d₁↦ & #SRI@Vbrcu & H)".
  iDestruct "H" as "(API1 & RecInfo1 & BIG_rL1 & %COND_info1_ptrs1)".
  set R1 := fold_hist ehist1.
  set ge1 := length ehist1 - 1.

  iAssert (@{Vbrcu} (∃ q, (d >> 1) ↦{q} #rList) ∗ (∃ q, (d >> 1) ↦{q} #rList))%I
    with "[d₁↦]" as "[d₁↦ [%q1 d₁↦']]".
  { iDestruct "d₁↦" as (?) "[ptr ptr']".
    iDestruct (view_at_elim with "⊒Vbrcu ptr'") as "ptr'".
    iSplitL "ptr"; iExists _; iFrame. }

  (* Close the invariant *)
  iMod ("Inv_close" with "[Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
    Hγav●1 Hγfen●1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1]") as "_".
  { repeat iExists _. iFrame "Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
      Hγav●1 Hγfen●1 ARE1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1".
    iFrame "HFR1 HFMono1 SRI@Vbrcu GEMI1". iPureIntro. split_and!; try done. }

  iModIntro. wp_read. iClear "d₁↦'". clear q1. wp_pures. rewrite -[Z.to_nat 0]/(0%nat).

  iDestruct "G" as (??????????????????? g_slot g_si g_vs g_e g_ehistF g_gehistF)
    "(%Hγd' & _ & g↦ & g₁↦ & †g & Slot & #⊒g_vs & #⊒g_vs_last & #GAS & %LASTg_vs & g_si=g_e & H)".
  iDestruct "H" as "(g_si↦γV & g_si'↦γV & eG & geG & #eGf & %EQrV & #geGf & H)".
  iDestruct "H" as "([%EQg_e %EQlen_g_gehistF] & BIGrV & Hγg & %DISJ_G_rV & Toks & Protected_G)".
  smr.helpers.encode.encode_agree Hγd.
  wp_read. wp_pure _ credit:"£". wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_bind (!ᵃᶜ _)%E.

  (* Inv access 2: read my guard's epoch *)
  Local Opaque RcuDomainInternal.
  iInv "Inv" as "H" "Inv_close".
  Local Transparent RcuDomainInternal.
  iMod (lc_fupd_elim_later_vprop with "£ H") as "H".
  iDestruct "H" as (?????????????????? info2 ptrs2 sbvmap2 slist2 rL2 ehist2
    gehist2 MaV2 Hfen2 Eg2 omog2 mog2 Vbg2) "H".
  iDestruct "H" as "(%Hγd' & Hγinfo●2 & Hγptrs●2 & Hγeh●2 & H)".
  iDestruct "H" as "(Hγgeh●2 & %EQlengehist2 & Hγrs●2 & Hγav●2 & %EQdomMaV2 & #ARE2 & Hγsb●2 & H)".
  iDestruct "H" as "(Hγrl●2 & (Hγfen●2 & #HFMono2 & #HFR2) & GEI2 & SI2 & UF2 & %Subehist2info2 & H)".
  iDestruct "H" as "([%VALlenehist2 %EQlenomog2] & Hγge●2 & d₂↦ & #GEMI2 & d↦ & d₁↦ & _ & H)".
  iDestruct "H" as "(API2 & RecInfo2 & BIG_rL2 & %COND_info2_ptrs2)".
  smr.helpers.encode.encode_agree Hγd.
  set R2 := fold_hist ehist2.
  set ge2 := length ehist2 - 1.

  iDestruct (sbs.(Slot_SeenSlot) with "Slot") as "#SeenSlot".
  wp_apply (sbs.(slot_read_value_spec) with "[$Hγsb●2 $SeenSlot]"); [solve_ndisj|].
  iIntros (vs2 n2 v2 V2) "((%Hvs2 & %vs2n2 & %LEn2) & Hγsb●2 & #⊒V2)".

  (* Prove that we've read latest guard epoch *)
  iDestruct (sbs.(SlotBag_lookup) with "Hγsb●2 Slot") as %[_ sbvmap2g_slot].
  rewrite sbvmap2g_slot in Hvs2. inversion Hvs2. subst vs2. clear Hvs2.
  apply lookup_lt_Some in vs2n2 as LTn2.
  have EQn2 : n2 = length g_vs - 1 by lia. subst n2.
  have EQv2 : v2 = Some g_e.
  { rewrite fmap_last last_lookup' vs2n2 in LASTg_vs. inversion LASTg_vs. done. }
  subst v2.

  (* Close the invariant *)
  iMod ("Inv_close" with "[Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
    Hγav●2 Hγfen●2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2]") as "_".
  { repeat iExists _. iFrame "Hγinfo●2 Hγptrs●2 Hγeh●2 Hγgeh●2 Hγrs●2 Hγsb●2 Hγrl●2
      Hγav●2 Hγfen●2 ARE2 GEI2 SI2 UF2 Hγge●2 d₂↦ d↦ d₁↦ API2 RecInfo2 BIG_rL2".
    iFrame "HFR2 HFMono2 SRI@Vbrcu GEMI2". iPureIntro. split_and!; try done. }

  iModIntro. wp_let.

  (* Apply `retired_node_new_spec` to createa new *retired node*,
     which is a node containing the information of the memory location we want to retire *)
  wp_apply (rls.(retired_node_new_spec) with "[//]").
  iIntros (rNode) "RNode". wp_let.
  iDestruct (view_at_elim with "⊒Vbrcu SRI@Vbrcu") as "SRI".
  iDestruct "SRI" as "(_ & IRL & _)".

  (* Inv access 3: execute `retired_list_push` to register the new retired node into the list *)
  awp_apply (rls.(retired_list_push_spec) _ _ _ _ _ _ _ _ (rcu_rlistN N) with "RNode IRL").
  Local Opaque RcuDomainInternal.
  iInv "Inv" as "H".
  Local Transparent RcuDomainInternal.
  iDestruct "H" as (?????????????????? info3 ptrs3 sbvmap3 slist3 rL3 ehist3
    gehist3 MaV3 Hfen3 Eg3 omog3 mog3 Vbg3) "H".
  iDestruct "H" as "(>%Hγd' & >Hγinfo●3 & >Hγptrs●3 & >Hγeh●3 & H)".
  iDestruct "H" as "(>Hγgeh●3 & >%EQlengehist3 & >Hγrs●3 & >Hγav●3 & >%EQdomMaV3 & #ARE3 & >Hγsb●3 & H)".
  iDestruct "H" as "(>Hγrl●3 & (>Hγfen●3 & >#HFMono3 & #HFR3) & >GEI3 & >SI3 & >UF3 & >%Subehist3info3 & H)".
  iDestruct "H" as "(>[%VALlenehist3 %EQlenomog3] & >Hγge●3 & >d₂↦ & >#GEMI3 & >d↦ & >d₁↦ & _ & H)".
  iDestruct "H" as "(API3 & >RecInfo3 & BIG_rL3 & >%COND_info3_ptrs3)".
  smr.helpers.encode.encode_agree Hγd.
  set R3 := fold_hist ehist3.
  set ge3 := length ehist3 - 1.

  iAaccIntro with "Hγrl●3".
  { iIntros "Hγrl●3". iModIntro. iSplitL "Hγinfo●3 Hγptrs●3 Hγeh●3 Hγgeh●3 Hγrs●3 Hγsb●3 Hγrl●3
      Hγav●3 Hγfen●3 GEI3 SI3 UF3 Hγge●3 d₂↦ d↦ d₁↦ API3 RecInfo3 BIG_rL3".
    - repeat iExists _. iFrame "Hγinfo●3 Hγptrs●3 Hγeh●3 Hγgeh●3 Hγrs●3 Hγsb●3 Hγrl●3
        Hγav●3 Hγfen●3 ARE3 GEI3 SI3 UF3 Hγge●3 d₂↦ d↦ d₁↦ API3 RecInfo3 BIG_rL3".
      iFrame "HFR3 HFMono3 SRI@Vbrcu GEMI3". iPureIntro. split_and!; try done.
    - iFrame. }

  iIntros "Hγrl●3".
  iDestruct "Perm" as (???????????????????????) "(%Hγd' & Tok & #a↪γinfo & l↪γptrs & a↪γU & a↪γR)".
  smr.helpers.encode.encode_agree Hγd.

  iAssert (⌜ l0 = l ∧ size_a = ty.(ty_size) ⌝)%I with "[-]" as %[-> ->].
  { iDestruct "BI" as (?????????????????????) "(%Hγd' & a↪γinfo' & _)".
    smr.helpers.encode.encode_agree Hγd.
    iDestruct (ghost_map_elem_agree with "a↪γinfo a↪γinfo'") as %EQ.
    inversion EQ. done. }

  iDestruct (ghost_map_lookup with "Hγinfo●3 a↪γinfo") as %info3a.
  iDestruct (epoch_history_auth_guard with "Hγeh●3 eG") as %LTg_eehist3.

  (* Prove that we can insert a new event
     by showing that guard's epoch is at least `ge3 - 1` *)
  iAssert (⌜ ge3 - 1 ≤ g_e ⌝)%I with "[-]" as %LEge3g_e.
  { iDestruct "SI3" as (?) "(_ & Hγe_nums◯ & _)".
    iDestruct (mono_nats_auth_lb_valid with "g_si=g_e Hγe_nums◯") as %Le; [set_solver-|].
    done. }

  (* Show that this node is not retired yet *)
  iDestruct "UF3" as "[HγU BIGγU]".
  iDestruct (big_sepM_delete with "BIGγU") as "[H BIGγU]"; [exact info3a|].
  iDestruct "H" as (U) "[a↪γU' %COND_a_ehist3]".
  iDestruct (ghost_vars_agree with "a↪γU a↪γU'") as %<-; [set_solver-|].
  have aNINehist3 : a ∉ fold_hist ehist3.
  { rewrite -COND_a_ehist3. unfold not. intros. done. }
  iCombine "a↪γU a↪γU'" as "a↪γU".
  iMod (ghost_vars_update true with "a↪γU") as "[a↪γU a↪γU']".

  (* Now add a new retire event into `epoch_history_auth` *)
  iMod "AU" as (?) "[H [_ Commit]]".
  iDestruct "H" as (????????????????????) "(%Hγd' & Hγinfo●3' & Hγrs●3')".
  smr.helpers.encode.encode_agree Hγd.
  iDestruct (ghost_map_auth_agree with "Hγinfo●3 Hγinfo●3'") as %<-.
  iDestruct (ghost_var_agree with "Hγrs●3 Hγrs●3'") as %<-.
  iCombine "Hγrs●3 Hγrs●3'" as "Hγrs●3".

  iDestruct (view_at_intro_incl with "P []") as (Vb) "(#⊒Vb & %LeVi_aVb & P@Vb)".
  { iDestruct "BI" as (?????????????????????) "(%Hγd' & a↪γinfo' & ⊒Vi_a & _)".
    smr.helpers.encode.encode_agree Hγd.
    iDestruct (ghost_map_elem_agree with "a↪γinfo a↪γinfo'") as %EQ.
    inversion EQ. iFrame "⊒Vi_a". }

  iMod (epoch_history_register_event _ _ _ _ a with "Hγeh●3 eG ⊒Vb") as "H"; [lia|done|..].
  iDestruct "H" as "(Hγeh●3 & eG & #a✓γeh)".
  iMod (ghost_var_update ({[a]} ∪ R3) with "Hγrs●3") as "[Hγrs●3 Hγrs●3']".
  iMod (ghost_map_insert_persist a Vb with "Hγav●3") as "[Hγav●3 #a↪γav]".
  { rewrite -not_elem_of_dom EQdomMaV3. done. }

  (* This is the commit point of retire function *)
  iMod ("Commit" with "[Hγrs●3' Hγinfo●3' P@Vb]") as "HΦ".
  { iSplitR "P@Vb"; last iSplitL.
    - repeat iExists _. iFrame. done.
    - repeat iExists _. iFrame "P@Vb a↪γav". done.
    - repeat iExists _. iFrame "⊒Vb a↪γav". done. }

  (* Prepare to close the invariant *)
  set ehist3' := alter (union {[a]}) g_e ehist3.
  have EQfoldehist3' : fold_hist ehist3' = {[a]} ∪ fold_hist ehist3.
  { subst ehist3'.
    have [Ie HIe] : is_Some (ehist3 !! g_e) by rewrite lookup_lt_is_Some.
    rewrite -{1}(take_drop g_e ehist3) alter_app_r_alt; [|by rewrite take_length; lia].
    rewrite take_length Nat.min_l; [|lia]. rewrite (_: g_e - g_e = 0); [|lia].
    erewrite drop_S; [|done]. simpl.
    rewrite (_: take g_e ehist3 ++ {[a]} ∪ Ie :: drop (S g_e) ehist3
              = take g_e ehist3 ++ [ {[a]} ∪ Ie ] ++ drop (S g_e) ehist3); last first.
    { clear. simplify_list_eq. done. }

    rewrite -{3}(take_drop g_e ehist3) (drop_S ehist3 Ie g_e); [|done].
    rewrite !fold_hist_app. simpl. set_solver-. }

  (* Re-establish `UnlinkFlags` invariant *)
  iAssert (UnlinkFlags γU info3 ehist3')%I with "[HγU BIGγU a↪γU']" as "UF3".
  { iFrame "HγU". iApply big_sepM_delete; [exact info3a|]. iSplitL "a↪γU'".
    - iExists _. iFrame. iPureIntro. split; [|done]. intros _.
      apply elem_of_fold_hist.

      have [Ie HIe] : is_Some (ehist3 !! g_e).
      { rewrite lookup_lt_is_Some. lia. }

      exists g_e,({[a]} ∪ Ie). split; [|set_solver-].
      rewrite list_lookup_alter HIe /=. done.
    - iApply (big_sepM_impl with "BIGγU"). iModIntro.
      iIntros (a' info' Ha') "H".
      iDestruct "H" as (U) "[a'↪γU %COND]". iExists _. iFrame "a'↪γU".
      iPureIntro. rewrite lookup_delete_Some in Ha'. destruct Ha' as [NEQaa' Ha'].

      have EQ : a' ∈ fold_hist ehist3 ↔ a' ∈ fold_hist ehist3'; [|by rewrite -EQ].
      rewrite EQfoldehist3'. set_solver +NEQaa'. }

  (* Re-establish `AlivePtrsInfo` invariant *)
  iAssert (▷ (AlivePtrsInfo N γtok γinfo γptrs γgeh γav ptrs3 ehist3' gehist3 ∗
    epoch_history_auth γgeh gehist3))%I with "[API3 Hγgeh●3]" as "[API3 >Hγgeh●3]".
  { iNext.
    iDestruct (big_sepM_impl_res with "Hγgeh●3 API3 []") as "[H1 H2]"; [|iFrame "H1 H2"].
    iModIntro. iIntros (l' a' Ha') "Hγgeh●3 H".
    iDestruct "H" as (size_a' γc_a' Vi_a' E_a' ev_init') "(H1 & H2 & H3 & H4 & H5 & CASE)".

    destruct (decide (a' = a)) as [->|NEQa'].
    - iDestruct (ghost_map_elem_agree with "a↪γinfo H1") as %EQ.
      inversion EQ. subst l' size_a' γc_a' Vi_a'. clear EQ.

      iAssert (⌜ E_a' ⊆ fold_hist (take (g_e + 2) gehist3) ⌝)%I with "[-]" as %Sub.
      { rewrite take_ge; [|lia]. rewrite elem_of_subseteq. iIntros (ev IN).
        iDestruct (big_sepS_elem_of with "H4") as "H"; [exact IN|].
        iDestruct (epoch_history_auth_event with "Hγgeh●3 H") as %?. done. }
      iFrame "Hγgeh●3".

      repeat iExists _. iFrame. iRight.
      have [Ie HIe] : is_Some (ehist3 !! g_e) by rewrite lookup_lt_is_Some.
      iExists g_e,({[a]} ∪ Ie),Vb. iFrame "a↪γav". iPureIntro.
      rewrite list_lookup_alter HIe. split_and!; try done. set_solver-.
    - iFrame. iDestruct "CASE" as "[CASE|CASE]".
      + iLeft. iDestruct "CASE" as %CASE. iPureIntro.
        rewrite EQfoldehist3'. set_solver +CASE NEQa'.
      + iRight. iDestruct "CASE" as (e Ie Vb') "[H (%Le & %HIe & %IN & %Sub)]".
        iFrame "H". destruct (decide (e = g_e)) as [->|NEQe].
        * iExists g_e,({[a]} ∪ Ie). iPureIntro.
          rewrite list_lookup_alter HIe. split_and!; try done. set_solver +IN.
        * iExists e,Ie. iPureIntro. rewrite list_lookup_alter_ne; [|done]. done. }

  (* Re-establish `AllRetireEvents` invariant *)
  iAssert (▷ AllRetireEvents γeh γav (<[a:=Vb]> MaV3))%I with "[]" as "ARE3'".
  { iNext. iApply big_sepM_insert; [by rewrite -not_elem_of_dom EQdomMaV3|]. iFrame "ARE3".
    iFrame "a↪γav a✓γeh". }

  have [Ig_e HIg_e] : is_Some (ehist3 !! g_e) by rewrite lookup_lt_is_Some.
  iDestruct (epoch_history_snapshot_get _ g_e with "Hγeh●3") as "#Ig_e◯".
  { rewrite list_lookup_alter HIg_e. done. }

  (* Close the invariant *)
  iModIntro. iSplitL "Hγinfo●3 Hγptrs●3 Hγeh●3 Hγgeh●3 Hγrs●3 Hγsb●3 Hγrl●3
    Hγav●3 Hγfen●3 GEI3 SI3 UF3 Hγge●3 d₂↦ d↦ d₁↦ API3 RecInfo3 BIG_rL3 a↪γU Tok l↪γptrs a↪γR".
  { iNext. repeat iExists _. iSplitR; [done|]. iFrame "Hγinfo●3 Hγptrs●3 Hγeh●3 Hγgeh●3
      Hγsb●3 Hγrl●3 Hγav●3 Hγfen●3 Hγge●3 ARE3' d₂↦ d↦ d₁↦". rewrite EQfoldehist3'. iFrame "Hγrs●3".
    have EQlen : length ehist3' = length ehist3 by rewrite alter_length. rewrite EQlen.
    iFrame "HFR3 HFMono3 GEI3 SI3 UF3 GEMI3 SRI@Vbrcu RecInfo3 API3".
    rewrite dom_insert_L EQdomMaV3. iSplitR; [done|]. iSplitR; [done|].
    iSplitR; last iSplitR; last iSplitL.
    - iPureIntro. have H : a ∈ dom info3 by rewrite elem_of_dom. set_solver +Subehist3info3 H.
    - iPureIntro. done.
    - simpl. iFrame "BIG_rL3". iExists a,_. iFrame "Ig_e◯". iSplitL; [|iPureIntro; set_solver-].
      repeat iExists _. iFrame. iFrame "a↪γinfo".
    - iPureIntro. rewrite take_alter; [done|]. lia. }

  iIntros "_". wp_seq.

  (* Apply `guard_drop_spec` to deallocate the guard *)
  wp_apply (guard_drop_spec with "[-HΦ Res]").
  { repeat iExists _. iSplitR; [done|]. iFrame. iFrame "D ⊒g_vs ⊒g_vs_last GAS eGf geGf".
    iPureIntro. split_and!; try done. }

  iIntros "_". iApply ("HΦ" with "Res").
Qed.

End rcu_retire.
