From iris.base_logic.lib Require Export ghost_map.
From gpfsl.base_logic Require Import history.
From gpfsl.examples.smr.algebra Require Export coPneset.
From gpfsl.examples.smr.logic Require Export token2 coP_ghost_map ghost_vars dvcinv mono_nats.
From gpfsl.examples.smr Require Import common.
From gpfsl.examples.smr.helpers Require Import set.

From iris.prelude Require Import options.

(* This file implements an `exchanges` mechanism described in https://doi.org/10.1145/2737924.2737992 (§5.1).
   It is used to convert between two different tokens: (1) `toks` resource
   (defined in `gpfsl-examples/smr/logic/token2.v`), and (2) `dvcinv_tok` and
   ⎡ l ↪c[γptrs] a ⎤ resources, where the former is used to access an internal
   invariant holding the physical resource for a node `a`. This conversion can
   be done with `exchange_get_ptr` and `exchange_return_ptr` lemmas (note that
   `stok` is a special case of `toks`). *)

Class reclamationG Σ := ReclamationG {
  #[export] recl_tokenG :: token2G Σ; (* γtok *)
  (* aid ↪□ (loc, size, γc, Vi) *)
  #[export] recl_infoG :: ghost_mapG Σ aid (loc * nat * gname * view); (* γinfo *)
  (* allocation status *)
  #[export] recl_ptrsG :: coP_ghost_mapG Σ loc aid; (* γptrs *)
  #[export] recl_view_invG :: dvcinvG Σ; (* γc *)
}.

Definition reclamationΣ : gFunctors :=
  #[ token2Σ
   ; ghost_mapΣ positive (loc * nat * gname * view)
   ; coP_ghost_mapΣ loc positive
   ; dvcinvΣ
   ].

Global Instance subG_reclamationΣ Σ :
  subG reclamationΣ Σ → reclamationG Σ.
Proof. solve_inG. Qed.

Section defs.
Context `{!reclamationG Σ, !noprolG Σ}.

Context (base_mgmtN base_ptrsN : namespace) (DISJ : base_mgmtN ## base_ptrsN).
Context (γtok γinfo γptrs γns γav : gname).

Definition exchN (l : loc) (a : aid) := base_mgmtN .@ "base" .@ "exch" .@ l .@ a.
Definition resN (l : loc) (a : aid) := base_ptrsN .@ l .@ "base" .@ a.

Definition Exchanges' (l : loc) (a : aid) (γc_a : gname) :=
  (( (* exchange cancelled; holds all the tokens *)
    ⎡ toks γtok {[a]} ⊤ ⎤
  ) ∨
  ( (* holds a finite set of tokens *)
    ∃ (ss : gset nat),
    ⎡ l ↪c[γptrs]{coPneset_complement (set_map ssid ss ∪ {[rsid]})} a ⎤ ∗
    dvcinv_tok γc_a (coPneset_complement (set_map ssid ss ∪ {[rsid]})) ∗
    ⎡ toks γtok {[a]} (gset_to_coPset (set_map sid ss)) ⎤
  ) ∨
  ( (* holds a cofinite set, but not ⊤, of tokens *)
    ∃ (ssc : gset nat) (cossc : coPneset),
    ⌜coPneset_coPset cossc = gset_to_coPset (set_map ssid ssc)⌝ ∗
    ⎡ l ↪c[γptrs]{cossc} a ⎤ ∗
    dvcinv_tok γc_a cossc ∗
    ⎡ toks γtok {[a]} (⊤ ∖ gset_to_coPset (set_map sid ssc)) ⎤
  ))%I.

Definition Exchanges (l : loc) (a : aid) (γc_a : gname) : vProp Σ :=
  inv (exchN l a) (Exchanges' l a γc_a).

Definition ResourceCInv l a γc (ty : type Σ) :=
  dvcinv γc (resN l a) (ty.(ty_res) l a).

End defs.


Section lemmas.
Context `{!reclamationG Σ, !noprolG Σ}.

Lemma exchange_cancel γtok γptrs γc_a
    (N : namespace) E (l : loc) (a : aid) :
  ↑exchN N l a ⊆ E →
  Exchanges N γtok γptrs l a γc_a -∗
  ⎡ toks γtok {[a]} ⊤ ⎤
  ={E}=∗
  ⎡ l ↪c[γptrs]{coPneset_complement {[rsid]}} a ⎤ ∗
  dvcinv_tok γc_a (coPneset_complement {[rsid]}).
Proof.
  iIntros (?) "#Ex TII".
  iInv "Ex" as ">[Ex'|[Ex'|Ex']]".
  - (* ⊤: contradiction since a have all tokens *)
    iDestruct ((toks_valid_2 _ _ _ ⊤) with "TII Ex'") as "%"; set_solver.
  - (* finite: should be empty, give all, get all *)
    iDestruct "Ex'" as (ss) "(pi & cinv & TIS)".
    iDestruct (toks_valid_2 with "TII TIS") as "%NotIn"; [set_solver|].
    assert (gset_to_coPset (set_map sid ss) = ∅) by set_solver.
    apply gset_to_coPset_empty_inv in H0.
    assert (ss = ∅) by set_solver. subst.
    rewrite set_map_empty union_empty_l_L.
    iSplitR "pi cinv"; iFrame; auto.
  - (* cofinite: contradiction since a have all tokens *)
    iDestruct "Ex'" as (ssc cossc Hco) "(pi & cinv & TIE)".
    iDestruct (toks_valid_2 with "TII TIE") as "%NotIn"; [set_solver|].
    by apply top_disjoint_difference_gset_to_coPset in NotIn.
Qed.

Local Lemma exchange_stok_give_token_set (ssc : gset nat) (idx : nat) :
  idx ∈ ssc →
  ⊤ ∖ gset_to_coPset (set_map sid ssc) ∪ {[sid idx]} =
  ⊤ ∖ gset_to_coPset (set_map sid (ssc ∖ {[idx]})).
Proof.
  intros.
  rewrite set_map_difference_L gset_to_coPset_difference.
  rewrite set_map_singleton_L gset_to_coPset_singleton.
  rewrite difference_difference_r; auto.
  rewrite singleton_subseteq_l.
  rewrite elem_of_gset_to_coPset elem_of_map. eauto.
Qed.

Lemma exchange_get_ptr γtok γptrs γc_a
    (N : namespace) E (l : loc) (a : aid) (idx : nat) :
  ↑exchN N l a ⊆ E →
  Exchanges N γtok γptrs l a γc_a -∗
  ⎡ stok γtok a idx ⎤ -∗
  |={E}=> (
    ⎡ l ↪c[γptrs]{{[ssid idx]}} a ⎤ ∗
    dvcinv_tok γc_a {[ssid idx]}
  ).
Proof.
  iIntros (?) "#Ex TII".
  iInv "Ex" as ">[Ex'|[Ex'|Ex']]".
  - (* ⊤: contradiction since a have a token *)
    iDestruct ((toks_valid_2 _ _ _ ⊤) with "TII Ex'") as "%"; set_solver.

  - (* finite: add idx to ss *)
    iDestruct "Ex'" as (ss) "(pi & cinv & TIS)".
    iDestruct (toks_valid_2 with "TII TIS") as "%NotIn"; [set_solver|].
    (* give token *)
    iCombine "TIS TII" as "TISi".
    rewrite toks_union_2; auto.
    iModIntro.
    rewrite -(gset_to_coPset_singleton (sid idx)) -gset_to_coPset_union.
    assert (set_map sid ss ∪ {[sid idx]} = set_map sid (ss ∪ {[idx]})) as ->.
    { rewrite set_map_union_L. set_solver. }
    rewrite disjoint_singleton_l in NotIn.
    (* separate pi and cinv *)
    rewrite elem_of_gset_to_coPset in NotIn.
    rewrite (complement_insert (set_map ssid ss ∪ {[rsid]}) (ssid idx)); last first.
    { apply not_elem_of_union. split; intro In.
      - apply elem_of_map in In.
        destruct In as [x [IdEQ In]]. apply ssid_injective in IdEQ.
        subst. apply NotIn, elem_of_map; eauto.
      - apply elem_of_singleton in In. by apply ssid_neq_rsid in In. }
    rewrite coP_ghost_map_elem_fractional; last first.
      { apply coPneset_disj_elem_of. set_solver. }
    iDestruct "pi" as "[pi spi]".
    rewrite dvcinv_tok_fractional; last first.
      { apply coPneset_disj_elem_of. set_solver. }
    iDestruct "cinv" as "[cinv scinv]".
    (* close *)
    iSplitR "pi cinv"; iFrame; auto.
    iNext. iRight; iLeft. iExists _. iFrame "∗#%".
    rewrite set_map_union_L set_map_singleton_L.
    assert (∀ (X Y Z : gset positive), X ∪ Y ∪ Z = X ∪ Z ∪ Y) as EQ by set_solver.
    rewrite EQ. iFrame.

  - (* cofinite: remove idx from ssc *)
    iDestruct "Ex'" as (ssc cossc Hco) "(pi & cinv & TIE)".
    iDestruct (toks_valid_2 with "TII TIE") as "%NotIn"; [set_solver|].
    assert (idx ∈ ssc) as Hin.
    { destruct (decide (idx ∈ ssc)); auto.
      rewrite disjoint_singleton_l elem_of_complement in NotIn.
      exfalso. apply NotIn.
      rewrite elem_of_gset_to_coPset elem_of_map.
      intro. destruct H0 as [x [Hsid Hx]].
      apply sid_injective in Hsid. set_solver. }

    (* prove non-empty *)
    assert (ssc ≠ ∅) as Hne.
    { intro. subst.
      rewrite set_map_empty gset_to_coPset_empty in Hco.
      exfalso. by eapply coPneset_nonempty. }

    (* give token *)
    iCombine "TIE TII" as "TIEi". rewrite toks_union_2; auto.
    rewrite exchange_stok_give_token_set; auto.
    iModIntro.
    (* close if ssc = {[idx]} *)
    destruct (decide (ssc = {[idx]})).
    { subst.
      rewrite difference_diag_L set_map_empty.
      rewrite gset_to_coPset_empty difference_empty_L.
      rewrite set_map_singleton_L gset_to_coPset_singleton in Hco.
      apply coPneset_is_singleton in Hco. subst.
      iSplitL "TIEi"; iFrame. done. }

    (* get ↪c and cinv *)
    assert (idx ∈ ssc) as Hi.
    { apply disjoint_subset in NotIn as Hsub.
      apply elem_of_subseteq_singleton in Hsub.
      apply elem_of_gset_to_coPset, elem_of_map in Hsub.
      destruct Hsub as [x [Hsidx Hssc]].
      apply sid_injective in Hsidx. by subst. }
    assert (ssc ∖ {[idx]} ≠ ∅) as Hine.
    { intro. apply empty_difference_subseteq_L in H0.
      by apply subset_of_singleton in H0 as [H0|H0]. }
    remember (gset_to_coPset (set_map ssid (ssc ∖ {[idx]}))) as co1.
    assert (co1 ≠ ∅) as co1ne.
    { intro. subst.
      apply gset_to_coPset_empty_inv in H0. set_solver. }
    apply coPneset_construct in co1ne as [co1E Hco1E].
    assert (cossc = co1E ∪ {[ssid idx]}).
    { apply coPneset_eq. simpl.
      rewrite Hco Hco1E Heqco1.
      rewrite -gset_to_coPset_singleton -gset_to_coPset_union.
      assert (set_map ssid (ssc ∖ {[idx]}) ∪ {[ssid idx]} =
        set_map ssid (ssc ∖ {[idx]} ∪ {[idx]})) as ->.
      { rewrite set_map_union_L. set_solver. }
      rewrite -gset_union_difference_L'; set_solver. }
    subst.
    assert (co1E ## {[ssid idx]}).
    { unfold disjoint, coPneset_disjoint. simpl.
      rewrite Hco1E disjoint_singleton_r. intro.
      rewrite elem_of_gset_to_coPset in H0. set_solver. }
    iDestruct (coP_ghost_map_elem_fractional with "pi") as "[pi pis]"; auto.
    iDestruct (dvcinv_tok_fractional with "cinv") as "[cinv cis]"; auto.

    (* close *)
    iSplitL "TIEi pi cinv".
    + iRight; iRight. repeat iExists _. iFrame "∗#%".
    + by iFrame.
Qed.

Local Lemma exchange_stok_get_token_set (ssc : gset nat) idx :
  idx ∉ ssc →
  ⊤ ∖ gset_to_coPset (set_map sid ssc) =
  ⊤ ∖ gset_to_coPset (set_map sid (ssc ∪ {[idx]})) ∪ {[sid idx]}.
Proof.
  intros.
  rewrite set_map_union_L gset_to_coPset_union.
  rewrite set_map_singleton_L gset_to_coPset_singleton.
  rewrite difference_union_difference.
  rewrite -union_difference_L'; auto.
  rewrite singleton_subseteq_l elem_of_difference. split; [set_solver|].
  rewrite elem_of_gset_to_coPset elem_of_map.
  intro. destruct H0 as [x [Hsid Hx]].
  apply sid_injective in Hsid. set_solver.
Qed.

Lemma exchange_return_ptr γtok γptrs γc_a
    (N : namespace) E l a idx :
  ↑exchN N l a ⊆ E →
  Exchanges N γtok γptrs l a γc_a -∗
  ⎡ l ↪c[γptrs]{{[ssid idx]}} a ⎤ -∗
  dvcinv_tok γc_a {[ssid idx]} -∗
  |={E}=> ⎡ stok γtok a idx ⎤.
Proof.
  iIntros (?) "#Ex pi cinv".
  iInv "Ex" as ">[Ex'|[Ex'|Ex']]".
  - (* ⊤: remove idx from ⊤ *)
    rewrite (top_union_difference {[sid idx]}).
    iDestruct (toks_union_2 with "Ex'") as "[TIE TII]"; [set_solver|].
    iModIntro. iSplitR "TII"; auto.
    iRight; iRight. iExists {[idx]}, _. iFrame.
    do 2 rewrite set_map_singleton_L.
    do 2 rewrite gset_to_coPset_singleton. auto.
  - (* finite: remove idx from ss *)
    iDestruct "Ex'" as (ss) "(Expi & Excinv & TIS)".
    iDestruct (coP_ghost_map.coP_ghost_map_elem_valid_2
      with "pi Expi") as "%".
    destruct H0 as [H0 _].
    apply coPneset_disj_elem_of in H0 as H0'.

    (* give l↪, cinv *)
    iCombine "pi Expi" as "Expi".
    rewrite -coP_ghost_map_elem_fractional; auto.
    iCombine "cinv Excinv" as "Excinv".
    rewrite -dvcinv_tok_fractional; auto.

    (* separate token *)
    apply coPneset_disj_elem_of in H0.
    apply elem_of_union in H0; destruct H0; last first.
    { by apply elem_of_singleton, ssid_neq_rsid in H0. }
    rewrite (union_difference_L {[sid idx]} (set_map sid ss)); last first.
    { rewrite elem_of_map in H0.
      destruct H0 as [x [H0 H1]]. apply ssid_injective in H0.
      subst. rewrite singleton_subseteq_l elem_of_map; eauto. }
    rewrite gset_to_coPset_union -toks_union_2; last first.
      { rewrite gset_to_coPset_difference gset_to_coPset_singleton.
        set_solver. }
    rewrite gset_to_coPset_singleton.
    iDestruct "TIS" as "[TII TISx]".

    (* close *)
    iModIntro. iSplitR "TII"; auto.
    rewrite -complement_delete; last set_solver.
    rewrite difference_union_distr_l_L.
    rewrite (difference_disjoint_L {[rsid]}); last first.
    { apply disjoint_singleton_r. intro.
      by apply elem_of_singleton, ssid_neq_rsid in H1. }
    assert (set_map ssid ss ∖ {[ssid idx]} = set_map ssid (ss ∖ {[idx]})) as ->.
    { rewrite set_map_difference_L. set_solver. }
    assert (set_map sid ss ∖ {[sid idx]} = set_map sid (ss ∖ {[idx]})) as ->.
    { rewrite set_map_difference_L. set_solver. }
    iRight; iLeft. iExists _. iFrame "∗#%".
  - (* cofinite: add idx to ss *)
    iDestruct "Ex'" as (ssc cossc Hco) "(Expi & Excinv & TIE)".
    iDestruct (coP_ghost_map_elem_valid_2 with "Expi pi") as %[D _].
    assert (idx ∉ ssc) as Hnotin.
    { revert D.
      unfold disjoint, coPneset_disjoint; simpl.
      rewrite Hco disjoint_singleton_r.
      rewrite elem_of_gset_to_coPset elem_of_map.
      intros. intro. apply D. eauto. }

    (* give l↪, cinv *)
    iCombine "Expi pi" as "pi".
    rewrite -coP_ghost_map_elem_fractional; auto.
    iCombine "Excinv cinv" as "cinv".
    rewrite -dvcinv_tok_fractional; auto.

    (* separate token *)
    rewrite (exchange_stok_get_token_set _ idx); auto.
    rewrite -toks_union_2; last first.
    { symmetry. apply disjoint_subset.
      rewrite set_map_union_L gset_to_coPset_union.
      rewrite set_map_singleton_L gset_to_coPset_singleton.
      set_solver. }
    iDestruct "TIE" as "[TIE T]".

    (* close *)
    iModIntro.
    iSplitL "TIE pi cinv".
    + iRight; iRight. iExists _,_. iFrame "∗#%". iPureIntro.
      simpl. rewrite Hco set_map_union_L set_map_singleton_L.
      rewrite gset_to_coPset_union gset_to_coPset_singleton. auto.
    + by iFrame.
Qed.

End lemmas.
