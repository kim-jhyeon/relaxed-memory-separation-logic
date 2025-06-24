From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.skiplist Require Import code_skiplist spec_skiplist proof_skiplist_def_lemma.
From gpfsl.examples.skiplist Require Import proof_skiplist_new proof_skiplist_insert proof_skiplist_delete.
From gpfsl.examples.skiplist Require Import proof_skiplist_find proof_skiplist_contains proof_skiplist_node_alloc.
From gpfsl.examples.skiplist Require Import proof_skiplist_insert_next_set proof_skiplist_delete_upper_level.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc reachability.

Definition skiplist_impl `{!noprolG Σ, !atomicG Σ, !skiplistG Σ}
  : skiplist_spec Σ := {|
    spec_skiplist.Key_Linearizable := Key_Linearizable;
    spec_skiplist.skiplist_new_spec := (skiplist_new_spec node_alloc_spec);
    spec_skiplist.skiplist_contains_spec := skiplist_contains_spec;
    spec_skiplist.skiplist_insert_spec := (skiplist_insert_spec skiplist_find_spec node_alloc_spec skiplist_insert_next_set_spec);
    spec_skiplist.skiplist_delete_spec := (skiplist_delete_spec skiplist_find_spec skiplist_delete_upper_level_spec);
  |}.
