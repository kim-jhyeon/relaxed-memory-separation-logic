From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.harris Require Import code_harris_operations_rcu spec_harris_rcu.
From gpfsl.examples.harris Require Import proof_harris_def_lemma_rcu proof_harris_new_rcu proof_harris_insert_rcu proof_harris_delete_rcu.
From gpfsl.examples.harris Require Import proof_harris_lookup_rcu proof_harris_michael_find_rcu.
From gpfsl.examples.harris Require Import proof_harris_find_rcu proof_harris_herlihy_shavit_find_rcu.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc reachability.
From gpfsl.examples.smr Require Import rcu.traversal_spec.

Definition harris_impl {N rcuN} `{!noprolG Σ, !atomicG Σ, !harrisG Σ}
  {rcu : rcu_traversal_spec Σ rcuN} (DISJ1 : N ## rcuN) (DISJ2 : N ## histN) (DISJ3 : rcuN ## histN)
  : harris_spec Σ N rcuN rcu := {|
    spec_harris_rcu.Key_Linearizable := Key_Linearizable;
    spec_harris_rcu.harris_new_spec := harris_new_spec N rcuN DISJ1 DISJ2 DISJ3 rcu;

    spec_harris_rcu.harris_lookup_spec := (harris_lookup_spec N rcuN DISJ1 DISJ2 DISJ3 rcu (harris_find rcu)
      (strong_spec_implies_weak N rcuN rcu (harris_find rcu) (harris_find_spec N rcuN DISJ1 DISJ2 DISJ3 rcu)));
    spec_harris_rcu.harris_insert_spec := (harris_insert_spec N rcuN DISJ1 DISJ2 DISJ3 rcu (harris_find rcu)
      (harris_find_spec N rcuN DISJ1 DISJ2 DISJ3 rcu));
    spec_harris_rcu.harris_delete_spec := (harris_delete_spec N rcuN DISJ1 DISJ2 DISJ3 rcu (harris_find rcu)
      (strong_spec_implies_weak N rcuN rcu (harris_find rcu) (harris_find_spec N rcuN DISJ1 DISJ2 DISJ3 rcu)));

    spec_harris_rcu.harris_michael_lookup_spec :=
      (harris_lookup_spec N rcuN DISJ1 DISJ2 DISJ3 rcu (harris_michael_find rcu)
      (strong_spec_implies_weak N rcuN rcu (harris_michael_find rcu) (harris_michael_find_spec N rcuN DISJ1 DISJ2 DISJ3 rcu)));
    spec_harris_rcu.harris_michael_insert_spec :=
      (harris_insert_spec N rcuN DISJ1 DISJ2 DISJ3 rcu (harris_michael_find rcu) (harris_michael_find_spec N rcuN DISJ1 DISJ2 DISJ3 rcu));
    spec_harris_rcu.harris_michael_delete_spec :=
      (harris_delete_spec N rcuN DISJ1 DISJ2 DISJ3 rcu (harris_michael_find rcu)
      (strong_spec_implies_weak N rcuN rcu (harris_michael_find rcu) (harris_michael_find_spec N rcuN DISJ1 DISJ2 DISJ3 rcu)));

    spec_harris_rcu.harris_herlihy_shavit_lookup_spec := (harris_lookup_spec N rcuN DISJ1 DISJ2 DISJ3 rcu harris_herlihy_shavit_find
      (harris_herlihy_shavit_find_spec N rcuN DISJ1 DISJ2 DISJ3 rcu));
  |}.
