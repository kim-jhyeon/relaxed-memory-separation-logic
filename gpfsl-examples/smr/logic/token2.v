From stdpp Require Import coPset.
From iris.algebra Require Import excl functions.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Export own.
From iris.prelude Require Import options.
From gpfsl.examples.smr Require Import helpers.set algebra.coPneset.

(* `token2 γ E1 E2` is an exclusive token ranging over a 2-dimensional space. It
   asserts an ownership of the token for all (x, y) where x ∈ E1, y ∈ E2. It
   can be allocated by the rule `token2_alloc`, and exclusiveness is guaranteed
   by the rule `token2_valid_1` and `token2_valid_2`. *)

Definition token2R : ucmra :=
  (positive * positive) -d> optionUR $ exclR $ unitO.

Definition to_token2 (E1 E2 : coPset) : token2R :=
  λ k, if bool_decide (k.1 ∈ E1 ∧ k.2 ∈ E2)
       then Excl' ()
       else None.

Section token2R_lemmas.
  Implicit Types (k : positive) (E : coPset).

  (* general token2 *)
  Lemma to_token2_valid E1 E2 :
    ✓ to_token2 E1 E2.
  Proof.
    intros x. unfold to_token2.
    by case bool_decide.
  Qed.

  (* TODO: upstream to Iris *)
  Lemma token2_update_each (R1 R2 : token2R) :
    (∀ x, R1 x ~~> R2 x) → R1 ~~> R2.
  Proof.
    intros H n mz V1 x. specialize (V1 x).
    destruct mz; simpl in *.
    - rewrite discrete_fun_lookup_op.
      rewrite discrete_fun_lookup_op in V1.
      by apply (H x n (Some (c x))).
    - by apply (H x n None).
  Qed.

  Lemma to_token2_lookup k1 k2 E1 E2 :
    k1 ∈ E1 → k2 ∈ E2 →
    to_token2 E1 E2 (k1, k2) = Excl' ().
  Proof. intros. unfold to_token2. by rewrite bool_decide_eq_true_2. Qed.

  Lemma to_token2_lookup_None k1 k2 E1 E2 :
    k1 ∉ E1 ∨ k2 ∉ E2 →
    to_token2 E1 E2 (k1, k2) = None.
  Proof.
    intros. unfold to_token2.
    rewrite bool_decide_eq_false_2; auto. set_solver.
  Qed.

  Local Ltac yes := (rewrite to_token2_lookup; auto).
  Local Ltac no := (rewrite to_token2_lookup_None; auto).

  Lemma to_token2_union_1 E1A E1B E2 :
    E1A ## E1B →
    to_token2 E1A E2 ⋅ to_token2 E1B E2
    ≡ to_token2 (E1A ∪ E1B) E2.
  Proof.
    intros DISJ (k1, k2). rewrite discrete_fun_lookup_op.
    destruct (decide (k1 ∈ E1A)); destruct (decide (k1 ∈ E1B));
    destruct (decide (k2 ∈ E2)).
    - set_solver.
    - set_solver.
    - yes. no. yes. set_solver.
    - no. no. no.
    - no. yes. yes. set_solver.
    - no. no. no.
    - no. no. no. set_solver.
    - no. no. no.
  Qed.

  Lemma to_token2_union_2 E1 E2A E2B :
    E2A ## E2B →
    to_token2 E1 E2A ⋅ to_token2 E1 E2B
    ≡ to_token2 E1 (E2A ∪ E2B).
  Proof.
    intros DISJ (k1, k2). rewrite discrete_fun_lookup_op.
    destruct (decide (k1 ∈ E1));
    destruct (decide (k2 ∈ E2A)); destruct (decide (k2 ∈ E2B)).
    - set_solver.
    - yes. no. yes. set_solver.
    - no. yes. yes. set_solver.
    - no. no. no. set_solver.
    - no. no. no.
    - no. no. no.
    - no. no. no.
    - no. no. no.
  Qed.

  Lemma to_token2_op E1A E1B E2A E2B :
    to_token2 E1A E2A ⋅ to_token2 E1B E2B
    = λ x, (to_token2 E1A E2A x) ⋅ (to_token2 E1B E2B x).
  Proof. auto. Qed.

  Lemma to_token2_insert_1 E1 E2 k :
    k ∉ E1 →
    to_token2 (E1 ∪ {[k]}) E2
    ≡ to_token2 E1 E2 ⋅ to_token2 {[k]} E2.
  Proof. intros. rewrite to_token2_union_1; set_solver. Qed.

  Lemma to_token2_insert_2 E1 E2 k :
    k ∉ E2 →
    to_token2 E1 (E2 ∪ {[k]})
    ≡ to_token2 E1 E2 ⋅ to_token2 E1 {[k]}.
  Proof. intros. rewrite to_token2_union_2; set_solver. Qed.
End token2R_lemmas.

Class token2G Σ := GhostVars2G {
  token2_inG : inG Σ (token2R);
}.
Local Existing Instance token2_inG.

Definition token2Σ : gFunctors := #[GFunctor token2R].

Global Instance subG_token2Σ {Σ} :
  subG token2Σ Σ → token2G Σ.
Proof. solve_inG. Qed.

Section def.
  Context `{!token2G Σ}.

  Definition token2_def (γ : gname) (E1 E2 : coPset) : iProp Σ :=
    own γ (to_token2 E1 E2).
  Definition token2_aux : seal (@token2_def). Proof. by eexists. Qed.
  Definition token2 := token2_aux.(unseal).
  Definition token2_unseal : @token2 = @token2_def := token2_aux.(seal_eq).
End def.

Section lemmas.
  Context `{!token2G Σ}.
  Implicit Types (k : positive) (E : coPset) (q : Qp).

  Local Ltac unseal := rewrite ?token2_unseal /token2_def.

  Lemma token2_valid_1 γ E1A E1B E2 :
    E2 ≠ ∅ →
    token2 γ E1A E2 -∗ token2 γ E1B E2
    -∗ ⌜E1A ## E1B⌝.
  Proof.
    unseal. iIntros (HE) "T1 T2".
    iCombine "T1 T2" gives %H. iPureIntro.
    rewrite to_token2_op in H.
    destruct (decide (E1A ∩ E1B = ∅)); first set_solver.

    destruct (coPset_choose (E1A ∩ E1B)) as [x Hx]; auto.
    destruct (coPset_choose E2) as [y Hy]; auto.
    specialize (H (x, y)); simpl in H.
    unfold to_token2 in H; simpl in H.
    do 2 (rewrite bool_decide_eq_true_2 in H; last set_solver).
    done.
  Qed.

  Lemma token2_valid_2 γ E1 E2A E2B :
    E1 ≠ ∅ →
    token2 γ E1 E2A -∗ token2 γ E1 E2B
    -∗ ⌜E2A ## E2B⌝.
  Proof.
    unseal. iIntros (HE) "T1 T2".
    iCombine "T1 T2" gives %?. iPureIntro.
    rewrite to_token2_op in H.
    destruct (decide (E2A ∩ E2B = ∅)); first set_solver.

    destruct (coPset_choose (E2A ∩ E2B)) as [x Hx]; auto.
    destruct (coPset_choose E1) as [y Hy]; auto.
    specialize (H (y, x)); simpl in H.
    unfold to_token2 in H; simpl in H.
    do 2 (rewrite bool_decide_eq_true_2 in H; last set_solver).
    done.
  Qed.

  Lemma token2_union_1 γ E1A E1B E2 :
    E1A ## E1B →
      token2 γ E1A E2 ∗ token2 γ E1B E2
    ⊣⊢ token2 γ (E1A ∪ E1B) E2.
  Proof. unseal. intros. by rewrite -own_op to_token2_union_1. Qed.

  Lemma token2_union_2 γ E1 E2A E2B :
    E2A ## E2B →
      token2 γ E1 E2A ∗ token2 γ E1 E2B
    ⊣⊢ token2 γ E1 (E2A ∪ E2B).
  Proof. unseal. intros. by rewrite -own_op to_token2_union_2. Qed.

  Lemma token2_get_subset_1 γ E1A E1B E2 :
    E1B ⊆ E1A →
      token2 γ E1A E2 ⊣⊢ token2 γ E1B E2 ∗ token2 γ (E1A ∖ E1B) E2.
  Proof.
    intro SUBSET. assert (E1A = E1B ∪ E1A ∖ E1B) as EQ.
    { rewrite union_comm_L -union_difference_L'; done. }
    rewrite {1}EQ -token2_union_1; [done|].
    apply disjoint_difference_r1. done.
  Qed.

  Lemma token2_get_subset_2 γ E1 E2A E2B :
    E2B ⊆ E2A →
      token2 γ E1 E2A ⊣⊢ token2 γ E1 E2B ∗ token2 γ E1 (E2A ∖ E2B).
  Proof.
    intro SUBSET. assert (E2A = E2B ∪ E2A ∖ E2B) as EQ.
    { rewrite union_comm_L -union_difference_L'; done. }
    rewrite {1}EQ -token2_union_2; [done|].
    apply disjoint_difference_r1. done.
  Qed.

  Lemma token2_get_empty_1 γ E :
    ⊢ |==> token2 γ ∅ E.
  Proof.
    unseal. iMod own_unit as "H". iApply (own_update with "H").
    apply token2_update_each.
    intros []???; rewrite to_token2_lookup_None; set_solver.
  Qed.

  Lemma token2_get_empty_2 γ E :
    ⊢ |==> token2 γ E ∅.
  Proof.
    unseal. iMod own_unit as "H". iApply (own_update with "H").
    apply token2_update_each.
    intros []???; rewrite to_token2_lookup_None; set_solver.
  Qed.

  Global Instance token2_timeless γ E1 E2 :
    Timeless (token2 γ E1 E2).
  Proof. unseal. apply _. Qed.

  Lemma token2_alloc_strong E1 E2 (P : gname → Prop) :
    pred_infinite P →
    ⊢ |==> ∃ γ, ⌜P γ⌝ ∗ token2 γ E1 E2.
  Proof.
    unseal. intros. iApply own_alloc_strong; auto.
    apply to_token2_valid.
  Qed.
  Lemma token2_alloc E1 E2 :
    ⊢ |==> ∃ γ, token2 γ E1 E2.
  Proof. unseal. iApply own_alloc. apply to_token2_valid. Qed.

  Lemma token2_insert_1 γ E1 E2 k :
    k ∉ E1 →
      token2 γ (E1 ∪ {[k]}) E2
    ⊣⊢ token2 γ E1 E2 ∗ token2 γ {[k]} E2.
  Proof. unseal. intros. by rewrite -own_op -to_token2_insert_1. Qed.

  Lemma token2_insert_2 γ E1 E2 k :
    k ∉ E2 →
      token2 γ E1 (E2 ∪ {[k]})
    ⊣⊢ token2 γ E1 E2 ∗ token2 γ E1 {[k]}.
  Proof. unseal. intros. by rewrite -own_op -to_token2_insert_2. Qed.
End lemmas.


(* Shield id 1%positive is reserved for retire permission *)
Definition rsid : positive := 1.
(* Shield id from slot index, for ghost map *)
Definition ssid (s : nat) : positive := Pos.succ $ Pos.of_succ_nat s.
(* Shield id from slot index, for tokens and vars2 *)
Definition sid := Pos.of_succ_nat.

(* Shield ids of slots [0..s] (exclusive) *)
Definition sids_to (s : nat) : coPset :=
  list_to_set (sid <$> (seq 0 s)).
(* Set of shield ids of slots [s..∞]. Example: [sids_from (length slist)] *)
Definition sids_from (s : nat) : coPset :=
  ⊤ ∖ sids_to s.

Definition sids_from' (s : nat) : coPneset :=
  coPneset_complement (list_to_set (sid <$> (seq 0 s))).

(* Sets of shields ids [s1..s2] (exclusive) *)
Definition sids_range (s1 s2 : nat) : coPset :=
  list_to_set (sid <$> (seq s1 (s2 - s1))).

Section token.
Context `{!token2G Σ}.

(* tokens for pointer ids [I] and shield ids [S] *)
Definition toks γ (I S : coPset) : iProp Σ :=
  token2 γ I S.
(* a token for pointer id [i] and *slot index* [s] *)
Definition stok γ (i : positive) (s : nat) : iProp Σ :=
  toks γ {[i]} {[sid s]}.
Definition stoks γ (I : coPset) (s : nat) : iProp Σ :=
  toks γ I {[sid s]}.
(* the special token owned by [Managed] *)
Definition rtok γ (i : positive) : iProp Σ :=
  toks γ {[i]} {[rsid]}.

End token.

(* sid, ssid, rsid *)
Section lemmas.

Lemma ssid_neq_rsid n : ssid n ≠ rsid.
Proof. unfold ssid, rsid. lia. Qed.

Global Instance sid_injective : Inj (=) (=) sid.
Proof. unfold sid. apply _. Qed.

Global Instance ssid_injective : Inj (=) (=) ssid.
Proof. unfold ssid. intro. lia. Qed.

Lemma sid_to_idx (s : positive) : ∃ n, s = sid n.
Proof. unfold sid. exists (Nat.pred (Pos.to_nat s)). lia. Qed.

(* sids_to *)

Lemma sids_to_0 : sids_to 0 = ∅.
Proof. done. Qed.

Lemma sids_from_0 : sids_from 0 = ⊤.
Proof. rewrite /sids_from sids_to_0. set_solver. Qed.

Lemma sids_from'_0 : sids_from' 0 = ⊤.
Proof. rewrite /sids_from' coPneset_eq. set_solver. Qed.

Lemma sids_to_S n : sids_to (S n) = sids_to n ∪ {[sid n]}.
Proof. unfold sids_to. rewrite seq_S. set_solver. Qed.

Lemma sids_to_gset n :
  gset_to_coPset (list_to_set (sid <$> seq 0 n)) = sids_to n.
Proof.
  unfold sids_to. induction n as [|n IH]. { set_solver. }
  rewrite -Nat.add_1_r seq_app fmap_app !list_to_set_app_L.
  rewrite gset_to_coPset_union. rewrite IH. f_equal.
  rewrite Nat.add_0_l.
  assert (list_to_set (sid <$> seq n 1) = ({[sid n]} : gset positive)) as ->.
  { simpl. set_solver. } rewrite gset_to_coPset_singleton. set_solver.
Qed.

Lemma sids_range_fold s1 s :
  list_to_set (sid <$> (seq s1 s)) = sids_range s1 (s1+s).
Proof. unfold sids_range. replace (s1+s-s1) with s by lia. done. Qed.

Lemma sids_to_sids_range n : sids_range 0 n = sids_to n.
Proof. unfold sids_range. replace (n-0) with n by lia. done. Qed.

Lemma NoDup_sids_to_inner n :
  NoDup (sid <$> seq 0 n).
Proof.
  rewrite NoDup_fmap.
  induction n as [|n IH]; [by apply NoDup_nil|].
  rewrite -Nat.add_1_r seq_app NoDup_app.
  split_and!; [done| |by apply NoDup_singleton].
  intros m ElemOf. simpl. rewrite elem_of_seq in ElemOf.
  rewrite elem_of_list_singleton. lia.
Qed.

Lemma sids_to_sid_disjoint m n :
  m ≤ n →
  sids_to m ## {[sid n]}.
Proof.
  induction m; intros; first set_solver.
  rewrite sids_to_S. apply disjoint_union_l. split.
  - apply IHm. lia.
  - apply disjoint_singleton_r, not_elem_of_singleton.
    unfold sid. lia.
Qed.

Lemma sids_to_not_elem_of m n :
  m ≤ n →
  sid n ∉ sids_to m.
Proof. rewrite -disjoint_singleton_r. apply sids_to_sid_disjoint. Qed.

Lemma sids_from_not_elem_of m n :
  n < m →
  sid n ∉ sids_from m.
Proof.
  intros. assert (sid n ∈ sids_to m); last first.
  { rewrite not_elem_of_difference. by right. }
  rewrite elem_of_list_to_set.
  apply elem_of_list_fmap_1, elem_of_seq. lia.
Qed.

Lemma sids_from_sid_disjoint m n :
  n < m →
  sids_from m ## {[sid n]}.
Proof. intros. apply disjoint_singleton_r, sids_from_not_elem_of. lia. Qed.

Lemma sids_from'_sid_disjoint m n :
  n < m →
  sids_from' m ## {[sid n]}.
Proof.
  intros. unfold sids_from'.
  rewrite coPneset_disj_iff. simpl.
  rewrite !sids_to_gset. fold (sids_from m).
  apply sids_from_sid_disjoint. done.
Qed.

Lemma sids_from_S n :
  sids_from n = sids_from (S n) ∪ {[sid n]}.
Proof.
  unfold sids_from. rewrite sids_to_S difference_union_distr_r_L.
  rewrite top_intersection_difference.
  rewrite -(union_difference_L' {[sid n]} (⊤ ∖ sids_to n)); auto.
  rewrite -disjoint_complement.
  symmetry. by apply sids_to_sid_disjoint.
Qed.

Lemma sids_from'_S n :
  sids_from' n = sids_from' (S n) ∪ {[sid n]}.
Proof.
  unfold sids_from'.
  rewrite coPneset_eq coPneset_union_eq -Nat.add_1_r /=.
  rewrite !sids_to_gset Nat.add_1_r.
  fold (sids_from n) (sids_from (S n)).
  apply sids_from_S.
Qed.

Lemma sids_to_sids_from_union n :
  sids_to n ∪ sids_from n = ⊤.
Proof. rewrite /sids_from (comm_L union) -top_union_difference //. Qed.

Lemma sids_to_sids_from_complement n :
  sids_to n = ⊤ ∖ sids_from n.
Proof. unfold sids_from. rewrite difference_difference_r_L; set_solver. Qed.

Lemma sids_range_split (s1 s2 s3 : nat) :
  s1 ≤ s2 ≤ s3 →
  sids_range s1 s3 = sids_range s1 s2 ∪ sids_range s2 s3.
Proof.
  intros. unfold sids_range. rewrite -list_to_set_app_L -fmap_app.
  rewrite (_ : s3 - s1 = (s2 - s1) + (s3 - s2)); last lia.
  have Hs2 : s2 = s1 + (s2 - s1) by lia.
  rewrite [in seq s2 _]Hs2. rewrite -seq_app. rewrite -Hs2. done.
Qed.

Lemma sids_range_empty (s : nat) :
  sids_range s s = ∅.
Proof. unfold sids_range. rewrite Nat.sub_diag //. Qed.

Lemma sids_range_singleton (s : nat) :
  sids_range s (s + 1) = {[sid s]}.
Proof. unfold sids_range. have -> : s + 1 - s = 1 by lia. simpl. set_solver. Qed.

Lemma sids_range_cons (s1 s2 : nat) :
  s1 < s2 →
  sids_range s1 s2 = {[sid s1]} ∪ sids_range (s1 + 1) s2.
Proof. intros. rewrite -sids_range_singleton -sids_range_split //. lia. Qed.

Lemma sids_to_sids_from_disjoint n :
  sids_to n ## sids_from n.
Proof. rewrite sids_to_sids_from_complement. set_solver. Qed.

Lemma sids_range_disjoint s1 s2 s3 s4 :
  s2 ≤ s3 →
  sids_range s1 s2 ## sids_range s3 s4.
Proof.
  intros. unfold sids_range. intro.
  do 2 rewrite elem_of_list_to_set.
  do 2 rewrite elem_of_list_fmap.
  intros [y0 [H0x H0in]] [y1 [H1x H1in]]; subst.
  apply sid_injective in H1x; subst.
  rewrite elem_of_seq in H0in.
  rewrite elem_of_seq in H1in.
  lia.
Qed.

Lemma sids_from_prefix (s1 s2 : nat) :
  s1 ≤ s2 →
  sids_from s1 = sids_range s1 s2 ∪ sids_from s2.
Proof.
  intros. unfold sids_from,sids_to,sids_range.
  rewrite (comm_L union).
  have [s Hs2] : ∃ s, s2 = s1 + s by exists (s2 - s1); lia.
  rewrite Hs2. replace (s1 + s - s1) with s by lia.
  rewrite seq_app fmap_app list_to_set_app_L. rewrite Nat.add_0_l.
  rewrite -difference_difference_l_L.
  rewrite -union_difference_L'; first done.
  rewrite -disjoint_complement.
  do 2 rewrite sids_range_fold.
  symmetry. by apply sids_range_disjoint.
Qed.

(* NOTE: disjoint lemmas are not fully general, but good enough? *)
Lemma sids_range_sids_from_disjoint (s1 s2 : nat) :
  s1 ≤ s2 →
  sids_range s1 s2 ## sids_from s2.
Proof.
  intros. unfold sids_range, sids_from, sids_to. intro.
  rewrite elem_of_list_to_set elem_of_difference.
  rewrite not_elem_of_list_to_set.
  do 2 rewrite elem_of_list_fmap.
  intros [y [-> Hy1]] [_ Hy2]. apply Hy2.
  exists y. split; auto.
  rewrite elem_of_seq. rewrite elem_of_seq in Hy1. lia.
Qed.

Lemma sid_sids_range_disjoint_cons (s1 s2 : nat) :
  {[sid s1]} ## sids_range (s1 + 1) s2.
Proof. rewrite -sids_range_singleton. by apply sids_range_disjoint. Qed.

Lemma sids_range_0_sids_to (s : nat) :
  sids_range 0 s = sids_to s.
Proof. unfold sids_range, sids_to. rewrite Nat.sub_0_r //. Qed.

Lemma sids_from_infinite n :
  set_infinite (sids_from n).
Proof.
  unfold sids_from, sids_to. apply difference_infinite.
  - apply top_infinite.
  - apply list_to_set_finite.
Qed.

Lemma sids_from_nonempty n :
  sids_from n ≠ ∅.
Proof.
  intro. eapply set_not_infinite_finite.
  - apply sids_from_infinite.
  - erewrite H. exists []. set_solver.
Qed.

Lemma big_sepL_sids_range_1 {PROP : bi} (Φ : coPset → PROP) `{!∀ x, Affine (Φ x)} {A}
    (s1 s2 : nat) (slist12 : list A) :
  (∀ E1 E2, E1 ## E2 → Φ E1 ∗ Φ E2 ⊣⊢ Φ (E1 ∪ E2)) →
  length slist12 = s2 - s1 →
  Φ (sids_range s1 s2) -∗ [∗ list] k ↦ _ ∈ slist12, Φ {[sid (s1 + k)]}.
Proof.
  iIntros (Hhomo Hlen) "range12".
  iInduction slist12 as [|] "IH" forall (s1 s2 Hlen).
  { rewrite big_sepL_nil //. }
  rewrite cons_length in Hlen.
  have LE12 : s1 < s2 by lia.
  have {}Hlen : length slist12 = s2 - (s1 + 1) by lia.
  rewrite big_sepL_cons. rewrite Nat.add_0_r.
  rewrite (sids_range_cons _ _ LE12).
  rewrite -Hhomo; last apply sid_sids_range_disjoint_cons.
  iDestruct "range12" as "[$ range1'2]".
  iSpecialize ("IH" $! (s1+1) s2 with "[%] range1'2"); first lia.
  (* NOTE: setoid_rewrite didn't work *)
  iApply (big_sepL_mono with "IH").
  iIntros (k??) "?". replace (s1 + 1 + k) with (s1 + S k) by lia. done.
Qed.

Lemma big_sepL_sids_range_2 {PROP : bi} (Φ : coPset → PROP)
    `{!∀ x, Affine (Φ x), !∀ x, Absorbing (Φ x)} {A}
    (s1 s2 : nat) (slist12 : list A) :
  (∀ E1 E2, E1 ## E2 → Φ E1 ∗ Φ E2 ⊣⊢ Φ (E1 ∪ E2)) →
  length slist12 = s2 - s1 →
  slist12 ≠ [] →
  ([∗ list] k ↦ _ ∈ slist12, Φ {[sid (s1 + k)]}) -∗ Φ (sids_range s1 s2).
Proof.
  intros Hhomo Hlen.
  have HH : ([∗ list] k ↦ _ ∈ slist12, Φ {[sid (s1 + k)]}) -∗
            ⌜slist12 = []⌝ ∨ Φ (sids_range s1 s2); last first.
  { iIntros (NE) "X". iDestruct (HH with "X") as "[%|?]"; done. }
  iIntros "range12".
  iInduction slist12 as [|] "IH" forall (s1 s2 Hlen).
  { rewrite big_sepL_nil //. by iLeft. }
  iRight.
  rewrite cons_length in Hlen.
  have LE12 : s1 < s2 by lia.
  have {}Hlen : length slist12 = s2 - (s1 + 1) by lia.
  rewrite big_sepL_cons. rewrite Nat.add_0_r.
  rewrite (sids_range_cons _ _ LE12).
  rewrite -Hhomo; last apply sid_sids_range_disjoint_cons.
  iDestruct "range12" as "[? range1'2]". (* Should not frame s1 here. *)
  iSpecialize ("IH" $! (s1+1) s2 with "[%] [range1'2]"); first lia.
  { iApply (big_sepL_mono with "range1'2").
    iIntros (k??) "?". replace (s1 + 1 + k) with (s1 + S k) by lia. done. }
  iDestruct "IH" as "[%|$]"; last by iFrame.
  subst slist12. simpl in *. assert (s2 = s1 + 1) as -> by lia.
  replace (sids_range (s1 + 1) (s1 + 1)) with (∅ : coPset); last first.
  { unfold sids_range. rewrite Nat.sub_diag //. }
  rewrite Hhomo; last set_solver. rewrite right_id_L //.
Qed.

End lemmas.

(* toks *)
Section lemmas.
Context `{!token2G Σ}.

Lemma toks_valid_1 γ E1A E1B E2 :
  E2 ≠ ∅ →
  toks γ E1A E2 -∗ toks γ E1B E2 -∗ ⌜E1A ## E1B⌝.
Proof.
  iIntros (H) "T1 T2".
  iDestruct (token2_valid_1 with "T1 T2") as "%"; auto.
Qed.

Lemma toks_valid_2 γ E1 E2A E2B :
  E1 ≠ ∅ →
  toks γ E1 E2A -∗ toks γ E1 E2B -∗ ⌜E2A ## E2B⌝.
Proof.
  iIntros (H) "T1 T2".
  iDestruct (token2_valid_2 with "T1 T2") as "%"; auto.
Qed.

Lemma toks_union_1 γ E1A E1B E2 :
  E1A ## E1B →
  toks γ E1A E2 ∗ toks γ E1B E2 ⊣⊢ toks γ (E1A ∪ E1B) E2.
Proof.
  intros. iIntros. iSplit.
  - iIntros "[T1 T2]".
    iApply token2_union_1; auto. iFrame.
  - iIntros "T".
    iDestruct (token2_union_1 with "T") as "[T1 T2]"; auto. iFrame.
Qed.

Lemma toks_union_2 γ E1 E2A E2B :
  E2A ## E2B →
  toks γ E1 E2A ∗ toks γ E1 E2B ⊣⊢ toks γ E1 (E2A ∪ E2B).
Proof.
  intros. iIntros. iSplit.
  - iIntros "[T1 T2]".
    iApply token2_union_2; auto. iFrame.
  - iIntros "T".
    iDestruct (token2_union_2 with "T") as "[T1 T2]"; auto. iFrame.
Qed.

Lemma toks_delete_1 γ E1 E2 X :
  X ⊆ E1 →
  toks γ E1 E2 ⊣⊢ toks γ (E1 ∖ X) E2 ∗ toks γ X E2.
Proof. intros. rewrite toks_union_1; last set_solver. by rewrite -union_difference_L'. Qed.

Lemma toks_delete_2 γ E1 E2 X :
  X ⊆ E2 →
  toks γ E1 E2 ⊣⊢ toks γ E1 (E2 ∖ X) ∗ toks γ E1 X.
Proof. intros. rewrite toks_union_2; last set_solver. by rewrite -union_difference_L'. Qed.

Lemma toks_get_empty_1 γ E :
  ⊢ |==> toks γ ∅ E.
Proof. unfold toks. iApply token2_get_empty_1. Qed.

Lemma toks_get_empty_2 γ E :
  ⊢ |==> toks γ E ∅.
Proof. unfold toks. iApply token2_get_empty_2. Qed.

End lemmas.
