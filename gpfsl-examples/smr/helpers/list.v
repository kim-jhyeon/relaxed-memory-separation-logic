From stdpp Require Import list.
From iris.prelude Require Import prelude.

Section list.
Local Open Scope nat.

Context {A B : Type} (f : A → B).
Implicit Types a : A.
Implicit Types b : B.
Implicit Types l : list A.

(* fmap *)

Lemma lookup_fmap_lt_Some l i b : f <$> l !! i = Some b → i < length l.
Proof. revert i. induction l; intros [|?] ?; naive_solver auto with arith. Qed.

(* prefix *)

Lemma prefix_lookup_fmap l1 l2 i b :
  f <$> l1 !! i = Some b → l1 `prefix_of` l2 → f <$> l2 !! i = Some b.
Proof. intros ? [k ->]. rewrite lookup_app_l; eauto using lookup_fmap_lt_Some. Qed.

Lemma prefix_of_reverse_cons l x :
  reverse l `prefix_of` reverse (x::l).
Proof. by apply suffix_prefix_reverse, suffix_cons_r. Qed.

Lemma prefix_cut l1 l2 :
  l1 `prefix_of` l2 ↔ l2 = l1 ++ (drop (length l1) l2).
Proof.
  split; intros PF.
  - destruct PF as [? ->]. f_equal. by rewrite drop_app_length.
  - by exists (drop (length l1) l2).
Qed.

Lemma prefix_app_cut l1 l2 :
  l1 `prefix_of` l1 ++ l2.
Proof. by exists l2. Qed.

Lemma prefix_singleton x l :
  [x] `prefix_of` l ↔ l !! 0 = Some x.
Proof.
  rewrite prefix_cut. split; intros PF.
  - by rewrite PF lookup_app.
  - destruct l; [discriminate PF|].
    rewrite lookup_cons in PF. by injection PF as [= <-].
Qed.

Lemma prefix_forall l1 l2 :
  l1 `prefix_of` l2 ↔ ∀ i, (i < length l1 → l1 !! i = l2 !! i).
Proof.
  split.
  - intros PF i [x Hx]%lookup_lt_is_Some_2. rewrite Hx. symmetry. apply (prefix_lookup_Some l1 l2); done.
  - intros lookup. rewrite prefix_cut. apply list_eq. intro i.
    destruct (decide (i < length l1)) as [LT|GE].
    + specialize (lookup i LT). rewrite lookup_app_l; done.
    + rewrite lookup_app_r; [|lia]. rewrite lookup_drop.
      f_equal. lia.
Qed.

Lemma prefix_length_eq l1 l2 :
  length l1 = length l2 → l1 `prefix_of` l2 → l1 = l2.
Proof.
  intros LenEq [l3 ->]. assert (l3 = []) as ->; [|by rewrite app_nil_r].
  rewrite app_length in LenEq. rewrite -length_zero_iff_nil. lia.
Qed.

Lemma prefix_app_same_length l1 l1' l2 l2' :
  length l1' = length l2' →
  l1 ++ l1' `prefix_of` l2 ++ l2' → l1 `prefix_of` l2.
Proof.
  intros Hlen Hpref.
  apply prefix_length in Hpref as Hlen'. rewrite !app_length in Hlen'.
  rewrite prefix_forall in Hpref. rewrite prefix_forall. intros i LEi.
  assert (i < length (l1 ++ l1')) as LEi_app. { rewrite app_length. lia. }
  specialize (Hpref i LEi_app).
  rewrite !lookup_app_l in Hpref; [done|lia..].
Qed.

(* head & last *)

Lemma head_drop i l :
  head (drop i l) = l !! i.
Proof.
  revert i; induction l; intros.
  - by rewrite drop_nil.
  - destruct i; simpl; auto.
Qed.

Lemma take_last i l :
  is_Some (l !! i) → last (take (S i) l) = l !! i.
Proof.
  intros [x H]. rewrite (take_S_r l i x); auto.
  by rewrite last_app.
Qed.

(* reverse *)

Lemma reverse_nil_inv l :
  reverse l = [] → l = [].
Proof. intros RevNil. apply (inj reverse). done. Qed.

Lemma rev_des l :
  l = [] ∨ ∃ x l', l = l' ++ [x].
Proof. destruct l using rev_ind; [left|right]; eauto. Qed.

Lemma reverse_rev l :
  reverse l = rev l.
Proof. by rewrite rev_alt. Qed.

Lemma NoDup_reverse l :
  NoDup l ↔ NoDup (reverse l).
Proof.
  assert (∀ l', NoDup l' → NoDup (reverse l')) as NoDupRev.
  { intros. apply NoDup_ListNoDup. rewrite reverse_rev.
    by apply NoDup_rev, NoDup_ListNoDup. }
  split; auto. intros Hl%NoDupRev.
  by rewrite reverse_involutive in Hl.
Qed.

Lemma notin_reverse l x :
  x ∉ l → x ∉ reverse l.
Proof. intros NotIn In. by rewrite elem_of_reverse in In. Qed.

(* snoc *)

Lemma snoc_length x l :
  length (l ++ [x]) = S (length l).
Proof. rewrite app_length; simpl. lia. Qed.

Lemma snoc_lookup x l :
  (l ++ [x]) !! length l = Some x.
Proof.
  rewrite lookup_app_r; last lia.
  replace (length l - length l) with 0 by lia. auto.
Qed.

Lemma snoc_lookup_inv x l :
  l !! (length l - 1) = Some x →
  ∃ l', l = l' ++ [x].
Proof.
  intros Lookup. destruct l as [|h l _] using rev_ind.
  { discriminate Lookup. }
  rewrite snoc_length in Lookup.
  replace (S (length l) - 1) with (length l) in Lookup by lia.
  rewrite snoc_lookup in Lookup. injection Lookup as [= <-]. eauto.
Qed.

Lemma NoDup_snoc x l :
  (NoDup l ∧ x ∉ l) ↔ NoDup (l ++ [x]).
Proof.
  split; intro NODUP.
  - apply NoDup_reverse. rewrite reverse_snoc.
    destruct NODUP as [NODUP NotIn]. apply NoDup_reverse in NODUP. constructor; auto.
    by apply notin_reverse.
  - apply NoDup_app in NODUP as [NODUP [HElemOf_l _]]. split; auto.
    intro ElemOf. apply HElemOf_l in ElemOf. by apply ElemOf, elem_of_list_singleton.
Qed.

Lemma elem_of_snoc l x y : x ∈ l ++ [y] ↔ x = y ∨ x ∈ l.
Proof.
  by rewrite -elem_of_reverse reverse_snoc
    elem_of_cons elem_of_reverse.
Qed.

Lemma not_elem_of_snoc l x y : x ∉ l ++ [y] ↔ x ≠ y ∧ x ∉ l.
Proof.
  rewrite -elem_of_reverse reverse_snoc
     elem_of_cons elem_of_reverse.
  split.
  - intro NotElem. split; intro; destruct NotElem; [by left|by right].
  - by intros [NE NotElem] [->|Elem].
Qed.

Lemma lookup_snoc_ne l x y i :
  x ≠ y → (l ++ [y]) !! i = Some x → l !! i = Some x.
Proof.
  intros NE ElemOf.
  destruct (decide (i = length l)) as [->|NE_l].
  { rewrite snoc_lookup in ElemOf. inversion ElemOf. congruence. }
  assert (i < length l) as LE.
  { apply lookup_lt_Some in ElemOf. rewrite app_length in ElemOf.
    simpl in ElemOf. lia. }
  rewrite lookup_app_l in ElemOf; done.
Qed.

(* seq *)

Lemma seq_nil_inv n :
  seq 0 n = [] → n = 0.
Proof.
  intros Hn_nil%(f_equal length).
  by rewrite seq_length in Hn_nil.
Qed.

(* alter *)

Lemma list_alter_insert g i l x :
  l !! i = Some x →
  alter g i l = <[i:= g x]> l.
Proof.
  revert l x. induction i; intros.
  - destruct l; auto; simpl. by injection H as [= <-].
  - destruct l; auto; simpl. rewrite -IHi; auto.
Qed.

(* take *)

Lemma take_snoc i l :
  i < length l →
  ∃ x, take (i + 1) l = take i l ++ [x].
Proof.
  intro LE. apply lookup_lt_is_Some_2 in LE as Some. destruct Some as [x Hi].
  exists x. apply list_eq.
  intro i'. destruct (decide (i' = i)) as [->|NE].
  - rewrite lookup_take; [|lia]. rewrite Hi.
    assert (i = length (take i l)) as Len.
    { rewrite take_length_le; lia. }
    rewrite {1}Len snoc_lookup. done.
  - destruct (decide (i' < i)) as [Lt|].
    + rewrite lookup_take; last lia.
      rewrite lookup_app_l; last first.
      { rewrite take_length_le; lia. }
      by rewrite lookup_take; last lia.
    + assert (i' > i) by lia.
      rewrite lookup_take_ge; last lia.
      rewrite lookup_ge_None_2; first done.
      rewrite app_length Nat.add_1_r take_length_le; lia.
Qed.

Lemma take_prefix_le i j l :
  i ≤ j →
  take i l `prefix_of` take j l.
Proof.
  revert i j. induction l as [|x l IHl]; intros.
  - by rewrite !take_nil.
  - destruct i,j; simpl.
    all: try apply prefix_nil; try lia.
    apply prefix_cons, IHl. lia.
Qed.

Lemma take_prefix i l :
  take i l `prefix_of` l.
Proof. rewrite -{2}(take_ge l (length l `max` i)); [|lia]. apply take_prefix_le. lia. Qed.

Lemma take_app_prefix i l1 l2 :
  i ≤ length l1 →
  take i (l1 ++ l2) `prefix_of` l1.
Proof. intros. rewrite take_app_le; auto. apply take_prefix. Qed.

Lemma take_cons' x i l :
  0 < i →
  take i (x :: l) = x :: take (i - 1) l.
Proof.
  intros LT. assert (∃ j : nat, i = S j) as [j ->]. { exists (i - 1). lia. }
  rewrite firstn_cons. repeat f_equal. lia.
Qed.

Lemma take_length_eq l :
  take (length l) l = l.
Proof.
  replace (take (length l) l) with (take (length l) (l ++ [])).
  - apply take_app_length.
  - by rewrite app_nil_r.
Qed.

End list.
