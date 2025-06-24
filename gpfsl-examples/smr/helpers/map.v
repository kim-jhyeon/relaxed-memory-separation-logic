From stdpp Require Import gmap coPset.
From iris.prelude Require Import prelude.

Section gmap.

Lemma top_difference_dom_union_not_in_singleton {A} k (m: gmap positive A):
  m !! k = None →
  ⊤ ∖ ({[k]} ∪ (gset_to_coPset (dom m))) ∪ {[k]} = ⊤ ∖ gset_to_coPset (dom m).
Proof.
  intro LookupNone.
  rewrite comm_L singleton_union_difference_L.
  rewrite subseteq_union_1_L; last by set_solver.
  rewrite difference_union_distr_l_L difference_diag_L union_empty_l_L.
  f_equal.
  assert (k ∉ gset_to_coPset (dom m)) as NotIn.
  { intro ElemOf. rewrite elem_of_gset_to_coPset elem_of_dom in ElemOf.
    destruct ElemOf. congruence. }
  set_solver.
Qed.

Definition range_list `{Countable K} {A: Type} (m: gmap K A) : list A :=
  snd <$> map_to_list m.

Lemma range_list_correct `{Countable K} {A: Type} (m: gmap K A) :
  ∀ x : A, x ∈ range_list m ↔ ∃ k, m !! k = Some x.
Proof.
  intros x. rewrite elem_of_list_fmap. split.
  - intros ([k a] & -> & In%elem_of_map_to_list). eauto.
  - intros [k Eqk]. exists (k,x). split; [done|].
    by rewrite elem_of_map_to_list.
Qed.

Definition range_f {E : Type} `{Countable K, Countable A} (f: E → A) (m: gmap K E) : gset A :=
  list_to_set (f <$> (range_list m)).

Lemma range_f_correct `{Countable K, Countable A} {E: Type} (f: E → A) (m: gmap K E) :
  ∀ x : A, x ∈ range_f f m ↔ ∃ k, f <$> m !! k = Some x.
Proof.
  intros x. rewrite /range_f elem_of_list_to_set elem_of_list_fmap.
  setoid_rewrite range_list_correct. split.
  - intros (e & -> & k & In). exists k. by rewrite In.
  - intros [k Eqk]. destruct (m !! k) as [e|] eqn: Eqk'; [|done].
    simpl in Eqk. simplify_eq. exists e. naive_solver.
Qed.

Definition range `{Countable K, Countable A} (m: gmap K A) := range_f id m.

Lemma range_insert `{Countable K, Countable A} (m: gmap K A) (k : K) (a : A)
  (FRESH: m !! k = None) :
  range (<[k := a]> m) = {[a]} ∪ range m.
Proof.
  rewrite -leibniz_equiv_iff => i.
  rewrite elem_of_union elem_of_singleton !range_f_correct.
  split.
  - intros [k' Eq']. case (decide (k' = k)) => ?.
    + subst k'. rewrite lookup_insert /= in Eq'. simplify_eq. by left.
    + rewrite lookup_insert_ne // in Eq'. right. by eexists.
  - intros [?|[k' Eq']].
    + subst i. exists k. by rewrite lookup_insert.
    + exists k'. rewrite lookup_insert_ne //. intros ?. subst k'.
      by rewrite FRESH in Eq'.
Qed.

Lemma range_correct `{Countable K, Countable A} (m: gmap K A) :
  ∀ x : A, x ∈ range m ↔ ∃ k, m !! k = Some x.
Proof.
  intros x. rewrite range_f_correct. split; intros [k Eq]; exists k.
  - destruct (m !! k); simpl in Eq; by simplify_eq.
  - by rewrite Eq.
Qed.

Lemma range_empty `{Countable K, Countable A} :
  (range (∅ : gmap K A)) = ∅.
Proof. done. Qed.

End gmap.
