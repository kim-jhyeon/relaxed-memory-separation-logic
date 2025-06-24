From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc reachability.
From gpfsl.examples.priority_queue Require Export
  spec_priority_queue
  proof_queue_def_lemma.
From gpfsl.examples.priority_queue Require Import
  code_priority_queue
  proof_queue_delete
  proof_queue_delete_upper_level
  proof_queue_find
  proof_queue_insert
  proof_queue_insert_next_set
  proof_queue_new
  proof_queue_node_alloc
  proof_removemin.

Definition priority_queue_impl Σ `{!noprolG Σ, !atomicG Σ, !queueG Σ}
  : priority_queue_spec Σ := {|
    spec_priority_queue.Key_Linearizable := Key_Linearizable;
    spec_priority_queue.queue_new_spec := queue_new_spec node_alloc_spec;
    spec_priority_queue.queue_insert_spec :=
      queue_insert_spec queue_find_spec node_alloc_spec queue_insert_next_set_spec
        (queue_delete_spec queue_find_spec queue_delete_upper_level_spec);
    spec_priority_queue.removeMin_spec :=
      removeMin_spec (queue_delete_spec queue_find_spec queue_delete_upper_level_spec);
  |}.
