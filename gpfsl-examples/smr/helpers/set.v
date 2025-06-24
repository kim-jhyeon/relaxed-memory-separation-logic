From stdpp Require Import sets gmap coPset.
From iris.prelude Require Import prelude.

Section gset.

Lemma set_map_difference {A B C D}
    `{Set_ B D, FinSet A C}
    (f : A → B) `{!Inj (=) (=) f} (X Y : C) :
  set_map (D:=D) f (X ∖ Y) ≡ set_map (D:=D) f X ∖ set_map (D:=D) f Y.
Proof.
  split; intro ElemOf.
  - rewrite elem_of_map in ElemOf.
    destruct ElemOf as [y [-> ElemOf]].
    rewrite elem_of_difference in ElemOf.
    destruct ElemOf as [ElemOf NotElemOf].
    rewrite elem_of_difference; split.
    + apply elem_of_map. eauto.
    + intro FElemOf. apply elem_of_map in FElemOf.
      destruct FElemOf as [y' [EQ FElemOf]].
      apply (inj _) in EQ. subst y'. congruence.
  - rewrite elem_of_difference in ElemOf.
    destruct ElemOf as [ElemOf NotElemOf].
    rewrite elem_of_map in ElemOf. destruct ElemOf as [y [-> ElemOf]].
    rewrite elem_of_map. exists y; split; auto.
    rewrite elem_of_difference; split; auto.
    intro ElemOf'. apply NotElemOf. rewrite elem_of_map; eauto.
  Qed.

Lemma set_map_difference_L {A B C D}
    `{Set_ B D, FinSet A C, !LeibnizEquiv D}
    (f : A → B) `{!Inj (=) (=) f}  (X Y : C) :
  set_map (D:=D) f (X ∖ Y) = set_map (D:=D) f X ∖ set_map (D:=D) f Y.
Proof. unfold_leibniz. by apply set_map_difference. Qed.

Lemma set_map_empty_iff {A B C D}
  `{Set_ B D, FinSet A C, !LeibnizEquiv D, !LeibnizEquiv C}
    (f : A → B) `{!Inj (=) (=) f} (X : C) :
  set_map (D:=D) f X = ∅ ↔ X = ∅.
Proof.
  split.
  - intro EqMap. rewrite elem_of_equiv_empty_L in EqMap.
    rewrite elem_of_equiv_empty_L. intros x In.
    specialize (EqMap (f x)). destruct EqMap.
    by apply (elem_of_map_2).
  - intros ->. by rewrite set_map_empty.
Qed.

Lemma subset_of_singleton x (X : gset nat) :
  X ⊆ {[x]} → X = ∅ ∨ X = {[x]}.
Proof.
  destruct (decide (X = ∅)); auto.
  rewrite elem_of_subseteq. intros. right.
  set_unfold. intros; split; intros; set_solver.
Qed.

Lemma gset_union_difference_L' (X Y : gset nat) :
  X ⊆ Y → Y = (Y ∖ X) ∪ X.
Proof. intros. rewrite (union_difference_L X Y); set_solver. Qed.

Lemma difference_diag `{Countable A} (X Y Z : gset A) :
  X ⊆ Z → Y ⊆ Z →
  (Z ∖ X) ∖ (Z ∖ Y) = Y ∖ X.
Proof. set_unfold. repeat (intros; split); set_solver. Qed.

Lemma difference_diag_single `{Countable A} (Y Z : gset A) :
  Y ⊆ Z →
  Z ∖ (Z ∖ Y) = Y.
Proof. set_unfold. repeat (intros; split); set_solver. Qed.

Lemma union_differnce_subst_difference_union `{Countable A} (X Y Z : gset A) :
  (X ∪ Y) ∖ Z ⊆ (X ∖ Z) ∪ (Y ∖ X).
Proof.
  set_unfold. intros i [[InX | InY] NotInZ]; [auto|].
  destruct (decide (i ∈ X)); auto.
Qed.

End gset.

Lemma difference_not_in_singletion `{Set_ A B} (x : A) (X : B) :
  x ∉ X → X ≡ X ∖ {[x]}.
Proof. set_solver. Qed.

Lemma difference_not_in_singletion_L `{Set_ A B, !LeibnizEquiv B} (x : A) (X : B) :
  x ∉ X → X = X ∖ {[x]}.
Proof. set_solver. Qed.

Section coPset.

Lemma coPset_choose (E : coPset) :
  E ≠ ∅ → ∃ x, x ∈ E.
Proof.
  intro NonEmpty. destruct (decide (set_finite E)) as [Fin|Inf].
  - apply dec_pred_finite_alt in Fin; last apply _.
    destruct Fin as [xs Hxs].
    destruct xs.
    + exfalso. apply NonEmpty. set_solver.
    + exists p. apply Hxs, elem_of_cons. by left.
  - exists (coPpick E). by apply coPpick_elem_of.
Qed.

Lemma top_disjoint_difference_gset_to_coPset X :
  (⊤ ## (⊤ ∖ (gset_to_coPset X))) → False.
Proof.
  intro Disj.
  assert (set_infinite (⊤ ∖ gset_to_coPset X)) as Inf.
  { apply difference_infinite; [apply top_infinite|apply gset_to_coPset_finite]. }
  set k := coPpick (⊤ ∖ gset_to_coPset X).
  assert (k ∈ (⊤ ∖ gset_to_coPset X)) as In.
  { apply coPpick_elem_of. rewrite -coPset_infinite_finite. apply Inf. }
  rewrite elem_of_disjoint in Disj. apply (Disj k); done.
Qed.

Lemma top_disjoint_gset_to_coPset X :
  X ≠ ∅ →
  (⊤ ## (gset_to_coPset X)) → False.
Proof.
  intros NotEmpty Disj.
  apply NotEmpty. rewrite elem_of_equiv_empty_L. intro x.
  intro ElemOf.
  rewrite elem_of_disjoint in Disj. apply (Disj x); [done|by rewrite elem_of_gset_to_coPset].
Qed.

Lemma disjoint_complement (X Y : coPset) :
  X ## Y ↔ X ⊆ ⊤ ∖ Y.
Proof. set_solver. Qed.

Lemma disjoint_subset (X Y : coPset) :
  X ## ⊤ ∖ Y ↔ X ⊆ Y.
Proof.
  rewrite elem_of_disjoint elem_of_subseteq.
  split; intros; set_solver.
Qed.

Lemma union_difference_L' (X Y : coPset) :
  X ⊆ Y → Y = (Y ∖ X) ∪ X.
Proof. intros. rewrite (union_difference_L X Y); set_solver. Qed.

Lemma difference_difference_r (X Y Z : coPset) :
  Z ⊆ Y → Y ⊆ X → X ∖ Y ∪ Z = X ∖ (Y ∖ Z).
Proof. intros. rewrite difference_difference_r_L. set_solver. Qed.

Lemma top_union_difference (E : coPset) :
  ⊤ = (⊤ ∖ E) ∪ E.
Proof. by apply union_difference_L'. Qed.

Lemma top_intersection_difference (X Y : coPset) :
  X ∩ (⊤ ∖ Y) = X ∖ Y.
Proof. set_solver. Qed.

Lemma difference_union_difference (X Y Z : coPset) :
  X ∖ (Y ∪ Z) = X ∖ Y ∖ Z.
Proof. set_solver. Qed.

Lemma top_difference_diag (X Y : coPset) :
  (⊤ ∖ X) ∖ (⊤ ∖ Y) = Y ∖ X.
Proof. set_unfold. repeat (intros; split); set_solver. Qed.

Lemma elem_of_complement x (E : coPset) :
  x ∈ ⊤ ∖ E ↔ x ∉ E.
Proof. set_solver. Qed.
End coPset.
