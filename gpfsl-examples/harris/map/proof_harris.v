From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.harris.map Require Import code_harris_operations spec_harris.
From gpfsl.examples.harris.map Require Import proof_harris_def_lemma proof_harris_new proof_harris_insert proof_harris_delete.
From gpfsl.examples.harris.map Require Import proof_harris_lookup proof_harris_find proof_harris_michael_find.
From gpfsl.examples.harris.map Require Import proof_harris_herlihy_shavit_find.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc reachability.

Definition harris_impl `{!noprolG Σ, !atomicG Σ, !harrisG Σ}
  : harris_spec Σ := {|
    spec_harris.Key_Linearizable := Key_Linearizable;
    spec_harris.harris_new_spec := harris_new_spec;

    spec_harris.harris_lookup_spec := (harris_lookup_spec harris_find (strong_spec_implies_weak harris_find harris_find_spec));
    spec_harris.harris_insert_spec := (harris_insert_spec harris_find harris_find_spec);
    spec_harris.harris_delete_spec := (harris_delete_spec harris_find (strong_spec_implies_weak harris_find harris_find_spec));

    spec_harris.harris_michael_lookup_spec :=
      (harris_lookup_spec harris_michael_find (strong_spec_implies_weak harris_michael_find harris_michael_find_spec));
    spec_harris.harris_michael_insert_spec :=
      (harris_insert_spec harris_michael_find harris_michael_find_spec);
    spec_harris.harris_michael_delete_spec :=
      (harris_delete_spec harris_michael_find (strong_spec_implies_weak harris_michael_find harris_michael_find_spec));

    spec_harris.harris_herlihy_shavit_lookup_spec := (harris_lookup_spec harris_herlihy_shavit_find harris_herlihy_shavit_find_spec);
  |}.
