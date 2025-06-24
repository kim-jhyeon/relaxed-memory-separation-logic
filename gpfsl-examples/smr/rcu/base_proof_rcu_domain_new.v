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

Section rcu_rcu_domain_new.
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

Lemma rcu_domain_new_spec :
  rcu_domain_new_spec' N code.rcu_domain_new (RcuDomain N sbs rls) RcuAuth.
Proof.
  rewrite /rcu_domain_new_spec'. intros. iIntros "_ HΦ".

  wp_lam. wp_apply new_delete.wp_new; [done|lia|done|].
  iIntros (d) "([†d|%] & d↦ & _)"; [|lia].
  do 2 (rewrite own_loc_na_vec_cons). rewrite own_loc_na_vec_singleton.
  rewrite shift_lblock_assoc /=. iDestruct "d↦" as "(d↦ & d₁↦ & d₂↦)".

  wp_let. wp_op. rewrite shift_0. wp_apply sbs.(slot_bag_new_spec); [done|].
  iIntros (γsb lBag) "(#ISB & Hγsb● & #SeenSlotList)". wp_write.

  wp_op. rewrite -[Z.to_nat 1]/(1%nat).
  wp_apply rls.(retired_list_new_spec); [done|].
  iIntros (rList) "(%γrl & #IRL & Hγrl●)". wp_write.

  wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_apply wp_fupd. wp_write.

  iCombine "d↦ d₁↦ d₂↦ ISB IRL" as "RES".
  iDestruct (view_at_intro with "RES") as (Vb) "[#⊒Vb (d↦ & d₁↦ & d₂↦ & #ISB@Vb & #IRL@Vb)]".

  (* Allocate resources *)
  iMod (@ghost_map_alloc_empty _ aid (loc * nat * gname * view)) as (γinfo) "[Hγinfo● Hγinfo●']".
  iMod coP_ghost_map_alloc_empty as (γptrs) "Hγptrs●".
  iMod epoch_history_alloc as (γeh) "(Hγeh● & eGs0 & eGs1 & eGs2 & eGs3 & #eGf)".
  iMod epoch_history_alloc as (γgeh) "(Hγgeh● & geGs0 & geGs1 & geGs2 & geGs3 & #geGf)".
  iMod (ghost_var_alloc (∅ : gset positive)) as (γrs) "[Hγrs● Hγrs●']".
  iMod (@ghost_map_alloc_empty _ aid view) as (γav) "Hγav●".
  iMod (mono_list_own_alloc (@nil HistFence_type)) as (γfen) "[Hγfen● _]".
  iMod (ghost_vars2_top_alloc false) as (γV) "HγV".
  iMod (ghost_vars_top_alloc false) as (γR) "HγR".
  iMod (mono_nats_own_alloc 2) as (γe_nums) "[Hγe_nums● #Hγe_nums◯]".
  iMod (token2_alloc ⊤ ⊤) as (γtok) "Toks".
  iMod (ghost_vars_top_alloc false) as (γU) "HγU".

  (* Initialize ghost resources for the global epoch field *)
  iAssert (|==> @{Vb} (∃ γge γges Vb' (eV : omo_event loc_event), ⊒Vb' ∗
    OmoAuth γge γges (1/2)%Qp [eV] (omo_append_w [] 0 []) [(0, (#3%nat, Vb'))] _ ∗ OmoEview γge {[0]} ∗
    append_only_loc (d >> 2) γge ∅ cas_only ∗ OmoEinfo γge 0 eV ∗ ⌜ eV.(omo_event.type) = WriteE (#3%nat, Vb') ∧ Vb ⊑ Vb' ⌝))%I
      with "[d₂↦]" as ">(%γge & %γges & %Vb' & %eV & #⊒Vb'@Vb & Hγge● & #⊒Mγge@Vb & d₂↦ & #e✓eV & [%eVEV %LeVbVb'])".
  { iAssert (@{Vb} ⊒Vb)%I with "[]" as "#⊒Vb@Vb"; [done|].
    iCombine "d₂↦ ⊒Vb@Vb" as "RES". rewrite -view_at_bupd.
    iApply (view_at_mono with "RES"); [done|]. iIntros "[d₂↦ #⊒Vb]".
    iMod (append_only_loc_cas_only_from_na_rel with "⊒Vb d₂↦") as (γge γges Vb' eV)
      "(#⊒Vb' & Hγge● & [#⊒Mγge@Vb' #⊒Vb@Vb'] & d₂↦ & _ & #e✓eV & [%eVEV _])"; [done|].
    iDestruct (view_at_elim with "⊒Vb' ⊒Mγge@Vb'") as "⊒Mγge".
    iModIntro. repeat iExists _. iFrame "∗#".
    iDestruct (view_at_unfold with "⊒Vb@Vb'") as "⊒Vb@Vb''". rewrite monPred_at_in. iDestruct "⊒Vb@Vb''" as %?.
    iPureIntro. split_and!; try done. }
  iEval (rewrite view_at_objective_iff) in "e✓eV Hγge●".
  iEval (rewrite view_at_unfold monPred_at_in) in "⊒Vb'@Vb".
  iDestruct "⊒Vb'@Vb" as %LeVb'Vb.
  have EQ : Vb' = Vb by solve_lat. subst Vb'.

  remember (encode (γsb, γrl, γtok, γinfo, γptrs, γeh, γgeh, γrs,
                    γU, γV, γR, γe_nums, γfen, γge, γges, γav, d, lBag, rList)) as γd eqn:Hγd.

  (* Construct invariant *)
  iAssert (AllRetireEvents γeh γav ∅)%I with "[]" as "#ARE".
  { iApply big_sepM_empty. done. }

  iAssert (HistFenceRes sbs γsb γge γges lBag [])%I with "[]" as "#HFR".
  { iApply big_sepL_nil. done. }

  iAssert (HistFenceMono γfen [])%I with "[]" as "#HFMono".
  { iApply big_sepL_nil. done. }

  iAssert (|==> GhostEpochInformations sbs γsb γV γeh γgeh γe_nums lBag 3 [] ∅)%I
      with "[HγV eGs0 eGs1 eGs2 eGs3 geGs0 geGs1 geGs2 geGs3]" as ">GEI".
  { rewrite /GhostEpochInformations. simpl.
    iEval (rewrite -{1}(sids_to_sids_from_union 2)) in "HγV".
    rewrite -ghost_vars2_union_1; [|apply sids_to_sids_from_disjoint].
    iDestruct "HγV" as "[H1 H2]".
    rewrite sids_from_S -ghost_vars2_union_1; [|apply sids_from_sid_disjoint; lia].
    iDestruct "H2" as "[H3 H2]".
    rewrite sids_from_S -ghost_vars2_union_1; [|apply sids_from_sid_disjoint; lia].
    iDestruct "H3" as "[H4 H3]". rewrite sids_from_0. iFrame.

    rewrite sids_to_0.
    iMod (ghost_vars2_get_empty_2 γV (sids_from 4) (1/2)%Qp false) as "H". iFrame "H".
    iMod (ghost_vars2_get_empty_2 γV (sids_to 2) (1/2)%Qp false) as "H1'".
    iModIntro. iSplitL "H1 H1'"; last iSplitL "H2".
    - simpl. rewrite sids_from_0. iFrame. done.
    - simpl. rewrite sids_from_0. iFrame.
    - simpl. rewrite sids_from_0. iFrame. }

  iAssert (SlotInfos γV γtok γeh γe_nums γfen [] ∅ 3)%I with "[Toks Hγe_nums●]" as "SI".
  { iExists ∅. simpl. rewrite sids_from_0. rewrite difference_empty_L. iFrame "∗#". iSplitL.
    - iPureIntro. split; [simpl; lia|].
      rewrite (_: fold_hist (take 1 [∅; ∅]) = ∅); [by rewrite gset_to_coPset_empty|]. done.
    - iSplitR; [iPureIntro; lia|]. iRight. done. }

  iAssert (UnlinkFlags γU ∅ [∅; ∅; ∅; ∅])%I with "[HγU]" as "UF".
  { rewrite /UnlinkFlags. rewrite big_sepM_empty.
    rewrite dom_empty_L gset_to_coPset_empty difference_empty_L. iFrame. }

  iAssert (GlobalEpochMsgInv sbs γsb γge γeh γgeh γfen lBag [0])%I with "[]" as "#GEMI".
  { iApply big_sepL_singleton. iExists _,Vb,_,_.
    iDestruct (view_at_mono_2 _ Vb with "eGf") as "eGf'"; [done|].
    iDestruct (view_at_mono_2 _ Vb with "geGf") as "geGf'"; [done|].
    iFrame "#". iPureIntro. rewrite eVEV /=. split_and!; try done. }

  iAssert (@{Vb} SeenRcuInit sbs rls γsb γrl γge lBag rList)%I with "[]" as "#SRI@Vb".
  { iFrame "ISB@Vb IRL@Vb ⊒Mγge@Vb". }

  iAssert (AlivePtrsInfo N γtok γinfo γptrs γgeh γav ∅ [∅; ∅; ∅; ∅] [∅; ∅; ∅; ∅])%I with "[]" as "API".
  { iApply big_sepM_empty. done. }

  iAssert (|==> ReclaimInfo γR γtok γeh ∅ 3)%I with "[HγR]" as ">RecInfo".
  { iExists ∅,∅. rewrite dom_empty_L gset_to_coPset_empty !difference_empty_L. iFrame.
    iMod (ghost_vars_get_empty γR true)%I as "[H _]". iFrame "H".
    iMod (ghost_vars_get_empty γR false)%I as "[H _]". iFrame "H".
    iMod (token2_get_empty_1 γtok ⊤) as "H". iFrame "H". iModIntro.
    iFrame "eGf". iPureIntro. split; [simpl; lia|].
    rewrite (_: fold_hist (take (3 - 2) [∅; ∅]) = ∅); [by rewrite gset_to_coPset_empty|]. done. }

  (* Initialize the invariant *)
  Local Opaque RcuDomainInternal.
  iMod (inv_alloc (rcu_invN N) _ (RcuDomainInternal N sbs rls γd d Vb) with "[-HΦ Hγinfo●' Hγrs●']") as "#Inv".
  { Local Transparent RcuDomainInternal.
    iNext. repeat iExists _. iFrame "Hγinfo● Hγptrs● Hγeh● Hγgeh● Hγsb● Hγrl●
      Hγav● Hγfen● ARE GEI SI UF Hγge● d₂↦ API RecInfo HFR HFMono SRI@Vb GEMI". simpl. iSplitR; [done|].
    rewrite (_: ∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ ∅))) = ∅); [|set_solver-]. rewrite shift_0. iFrame.
    iPureIntro. split_and!; try done. intros. destruct H0 as (x & Hx & _). done. }

  iModIntro. iApply ("HΦ" $! γd d). iSplitR.
  - iExists Vb. iFrame "⊒Vb Inv".
  - repeat iExists _. iSplitR; [done|]. iFrame.
Qed.

End rcu_rcu_domain_new.
