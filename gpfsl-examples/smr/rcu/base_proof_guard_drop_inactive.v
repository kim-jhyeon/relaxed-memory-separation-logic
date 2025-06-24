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

Section rcu_guard_drop_inactive.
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

Lemma guard_drop_inactive_spec :
  guard_drop_inactive_spec' code.rcu_guard_drop (BaseInactive N sbs rls).
Proof.
  rewrite /guard_drop_inactive_spec'. intros. iIntros "G HΦ".
  iDestruct "G" as (??????????????????? g_slot g_si g_vs) "H".
  iDestruct "H" as "(%Hγd & #D & g↦ & g₁↦ & †g & Slot & %LASTg_vs & #⊒g_vs & #⊒g_vs_last & g_si↦γV)".

  wp_pure _ credit:"£". wp_pures. rewrite !shift_0. wp_read. wp_let.
  iDestruct "⊒g_vs_last" as (V0) "[⊒V0 %LASTg_vs']".
  have LASTg_vs'' : last g_vs = Some (None, V0).
  { destruct (last g_vs) eqn:Hlast; last first.
    { rewrite fmap_last Hlast in LASTg_vs. done. }
    rewrite !fmap_last !Hlast in LASTg_vs LASTg_vs'.
    destruct p as [x y]. inversion LASTg_vs. inversion LASTg_vs'. done. }
  clear LASTg_vs LASTg_vs'. rename LASTg_vs'' into LASTg_vs.

  iPoseProof "D" as (?) "[⊒Vbrcu Inv]".

  (* Inv access 1: execute `slot_unset` *)
  have DISJslotN : (rcu_slotN N) ## histN by solve_ndisj.
  awp_apply (sbs.(slot_unset_spec) _ _ _ _ _ _ _ (rcu_slotN N) DISJslotN with "Slot ⊒V0").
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
      iFrame "HFR1 HFMono1 SRI@Vbrcu GEMI1". iPureIntro. split_and!; try done.
    - iFrame. }

  iIntros "([%slist1g_si %sbvmap1g_slot] & Hγsb●1 & Slot)".
  set sbvmap1' := <[g_slot:=g_vs ++ [(None, V0)]]> sbvmap1.

  (* Re-establish `GhostEpochInformations` resource before closing the invariant *)
  iAssert (GhostEpochInformations sbs γsb γV γeh γgeh γe_nums lBag ge1 slist1 sbvmap1')%I with "[GEI1]" as "GEI1".
  { iDestruct "GEI1" as "($ & GEI1b & GEI1c & $)".

    iAssert (□ (∀ ge, GE_minus sbs γsb γV γeh γgeh γe_nums lBag ge slist1 sbvmap1 -∗
        GE_minus sbs γsb γV γeh γgeh γe_nums lBag ge slist1 sbvmap1'))%I with "[]" as "#UPD".
    { iModIntro. iIntros (ge) "GEM". iDestruct "GEM" as "($&$&$& BIG)".
      iApply (big_sepL_impl with "BIG"). iModIntro.
      iIntros (si slot slist1si) "H". iDestruct "H" as (?) "[$ CASE_Aflag]".

      destruct Aflag; [|iFrame].
      iDestruct "CASE_Aflag" as (?) "[[%Hvs %LASTvs] $]". iExists vs. iPureIntro. split; [|done].
      rewrite lookup_insert_ne; [done|]. unfold not. intros. subst slot.
      rewrite sbvmap1g_slot in Hvs. inversion Hvs. subst vs. clear Hvs.
      rewrite fmap_last LASTg_vs in LASTvs. inversion LASTvs. }

    iDestruct ("UPD" with "GEI1b") as "$".
    iDestruct ("UPD" with "GEI1c") as "$". }

  (* Re-establish the `SlotInfos` resource before closing the invariant *)
  iAssert (SlotInfos γV γtok γeh γe_nums γfen slist1 sbvmap1' ge1)%I with "[SI1]" as "SI1".
  { iDestruct "SI1" as (reclaimable1) "($&$&$&$& BIG)".
    iApply (big_sepL_impl with "BIG"). iModIntro.
    iIntros (si slot slist1si) "H".
    iDestruct "H" as (???) "((%Hvs & %Nvs & %INCview & %INCepoch & %UBge1) & #SMI &$&$& CASE_Aflag)".

    destruct (decide (slot = g_slot)) as [->|NEQslot]; last first.
    { iExists vs. iFrame "CASE_Aflag SMI". iPureIntro. rewrite lookup_insert_ne; [|done]. done. }

    rewrite sbvmap1g_slot in Hvs. inversion Hvs. subst vs. clear Hvs.
    destruct Aflag.
    { iExFalso.
      iDestruct "CASE_Aflag" as (???) "(_ & _ & _ & _ & [%LAST _])".
      rewrite fmap_last LASTg_vs in LAST. inversion LAST. }

    iExists (g_vs ++ [(None, V0)]). iDestruct "CASE_Aflag" as "[$ H]". iSplitR; last iSplitR.
    - iPureIntro. rewrite lookup_insert. split_and!; try done.
      + unfold not. intros H. apply (f_equal length) in H. rewrite app_length /= in H. lia.
      + intros i j Vi Vj Hi Hj LEij.
        apply lookup_lt_Some in Hj as LTj. rewrite fmap_length app_length /= in LTj.
        destruct (decide (j = i)) as [->|NEQji].
        { rewrite Hi in Hj. inversion Hj. done. }

        destruct (decide (j = length g_vs)) as [->|NEQj].
        * rewrite list_lookup_fmap lookup_app_1_eq in Hj. inversion Hj. subst Vj. clear Hj.
          rewrite list_lookup_fmap lookup_app_l in Hi; [|lia]. rewrite -list_lookup_fmap in Hi.
          eapply (INCview i (length g_vs - 1)); [done| |lia].
          rewrite list_lookup_fmap -last_lookup' LASTg_vs. done.
        * rewrite list_lookup_fmap lookup_app_l in Hi; [|lia]. rewrite -list_lookup_fmap in Hi.
          rewrite list_lookup_fmap lookup_app_l in Hj; [|lia]. rewrite -list_lookup_fmap in Hj.
          eapply (INCview i j); done.
      + intros i j ei ej Hi Hj LEij.
        apply lookup_lt_Some in Hj as LTj. rewrite fmap_length app_length /= in LTj.
        destruct (decide (j = length g_vs)) as [->|NEQj].
        { rewrite list_lookup_fmap lookup_app_1_eq in Hj. inversion Hj. }
        rewrite list_lookup_fmap lookup_app_l in Hi; [|lia]. rewrite -list_lookup_fmap in Hi.
        rewrite list_lookup_fmap lookup_app_l in Hj; [|lia]. rewrite -list_lookup_fmap in Hj.
        eapply (INCepoch i j); done.
      + intros i e Hi. apply lookup_lt_Some in Hi as LTi. rewrite fmap_length app_length /= in LTi.
        destruct (decide (i = length g_vs)) as [->|NEQi].
        { rewrite list_lookup_fmap lookup_app_1_eq in Hi. inversion Hi. }
        rewrite list_lookup_fmap lookup_app_l in Hi; [|lia]. rewrite -list_lookup_fmap in Hi.
        eapply UBge1. done.
    - iApply big_sepL2_adj_snoc; [done|]. iFrame "SMI".
      repeat iExists _. iSplitR; [done|]. done.
    - iDestruct "H" as (ge') "($&$& [CASE|[CASE|CASE]])".
      + iDestruct "CASE" as "[[%i %Hi] ->]". iLeft. iPureIntro. split; [|done].
        exists i. rewrite list_lookup_fmap_Some in Hi. destruct Hi as (y & Hi & EQ).
        apply lookup_lt_Some in Hi as LTi.
        rewrite list_lookup_fmap lookup_app_l; [|done]. rewrite Hi EQ. done.
      + iRight. iLeft. iDestruct "CASE" as (fidx hfen) "[$ [%EQ %COND]]". iPureIntro. split; [done|].
        intros vs' Hvs'. apply COND in Hvs' as H. destruct H as (i & LEi & CASE).
        exists i. split; [done|].
        have LTi : i < length g_vs.
        { destruct CASE as [H|H]; apply lookup_lt_Some in H; rewrite fmap_length in H; done. }
        rewrite list_lookup_fmap !lookup_app_l; [|done..]. rewrite -list_lookup_fmap. done.
      + iRight. iRight. iFrame. }

  (* Close the invariant *)
  iModIntro. iSplitL "Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
    Hγav●1 Hγfen●1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1".
  { repeat iExists _. iFrame "Hγinfo●1 Hγptrs●1 Hγeh●1 Hγgeh●1 Hγrs●1 Hγsb●1 Hγrl●1
      Hγav●1 Hγfen●1 ARE1 GEI1 SI1 UF1 Hγge●1 d₂↦ d↦ d₁↦ API1 RecInfo1 BIG_rL1".
    iFrame "HFR1 HFMono1 SRI@Vbrcu GEMI1". iPureIntro. split_and!; try done. }

  iIntros "_". wp_seq.

  (* Deallocate the memory locations for the internal fields of this guard *)
  wp_apply (new_delete.wp_delete _ _ _ _ [ #g_slot; #d] with "[g↦ g₁↦ †g]"); [solve_ndisj|simpl;lia|..].
  { simpl. iSplitR "†g"; [|by iLeft].
    rewrite own_loc_na_vec_cons own_loc_na_vec_singleton. iFrame. }

  iApply "HΦ".
Qed.

End rcu_guard_drop_inactive.
