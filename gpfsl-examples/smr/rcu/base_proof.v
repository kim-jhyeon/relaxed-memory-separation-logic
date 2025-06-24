From iris.algebra Require Import auth gset.
From iris.base_logic.lib Require Import invariants ghost_map ghost_var.
From iris.proofmode Require Import tactics.
From gpfsl Require Import proofmode notation.
From gpfsl.examples.smr Require Import proof_slot_bag_onat proof_retired_list.
From gpfsl.examples.smr.logic Require Import token2 coP_ghost_map epoch_history mono_nats ghost_vars reclamation dvcinv.
From gpfsl.examples.smr.rcu Require Import code base_spec base_proof_def_lemma base_proof_guard_activate base_proof_guard_deactivate.
From gpfsl.examples.smr.rcu Require Import base_proof_guard_acc base_proof_guard_protected base_proof_do_reclamation.
From gpfsl.examples.smr.rcu Require Import base_proof_retire base_proof_rcu_domain_register base_proof_guard_new base_proof_guard_drop.
From gpfsl.examples.smr.rcu Require Import base_proof_guard_drop_inactive base_proof_rcu_domain_new base_proof_rcu_auth_guard_subset.
From gpfsl.examples.smr.rcu Require Import base_proof_guard_not_retired base_proof_guard_seen_retired base_proof_guardedblockinfo_agree.
From gpfsl.examples.smr.rcu Require Import base_proof_guard_retireperm_agree base_proof_seenretired_retiredinfo.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc.
From iris.prelude Require Import prelude.
From gpfsl.logic Require Import logatom atomics invariants readonly_ptsto.

Set Printing Projections.

(* This file constructs `rcu_base_spec` record (defined in `gpfsl-examples/smr/rcu/base_spec.v`)
   which lists the collection of specifications that RCU base specificiation should satisfy.
   This ensures that we have fully verified the base specification. *)

Class rcu_fullG Σ := RCUFULLG {
  #[local] rcu_onlyG :: rcuG Σ;
  #[local] rcu_slot_bagG :: slot_bagG Σ;
  #[local] rcu_roptrsG :: ro_ptstoG Σ;
}.

Definition rcu_fullΣ : gFunctors :=
  #[ rcuΣ
   ; slot_bagΣ
   ; ro_ptstoΣ
   ].

Global Instance subG_rcu_fullΣ {Σ} :
  subG rcu_fullΣ Σ → rcu_fullG Σ.
Proof. solve_inG. Qed.

Definition rcu_code : base_spec.rcu_code := {|
  base_spec.rcu_domain_new := code.rcu_domain_new;
  base_spec.rcu_domain_retire := code.rcu_domain_retire;
  base_spec.rcu_domain_do_reclamation := code.rcu_domain_do_reclamation;
  base_spec.guard_new := code.rcu_guard_new;
  base_spec.guard_activate := code.rcu_guard_activate;
  base_spec.guard_deactivate := code.rcu_guard_deactivate;
  base_spec.guard_drop := code.rcu_guard_drop;
|}.

Definition rcu_impl {N} `{!noprolG Σ, !atomicG Σ, !rcu_fullG Σ}
  (sbs := slot_bag_impl Σ) (rls := retired_list_impl Σ) (DISJ : N ## histN)
  : rcu_base_spec Σ N := {|
    base_spec.rcu_spec_code := rcu_code;

    base_spec.rcu_domain_new_spec := rcu_domain_new_spec N sbs rls;
    base_spec.RcuDomain_register := RcuDomain_register N DISJ sbs rls;
    base_spec.guard_new_spec := guard_new_spec N DISJ sbs rls;
    base_spec.guard_activate_spec := guard_activate_spec N DISJ sbs rls;
    base_spec.rcu_auth_guard_subset := rcu_auth_guard_subset N sbs rls;
    base_spec.Guard_not_retired := Guard_not_retired N sbs rls;
    base_spec.Guard_seen_retired := Guard_seen_retired N sbs rls;
    base_spec.Guard_protected := Guard_protected N sbs rls;
    base_spec.Guard_acc := Guard_acc N sbs rls;
    base_spec.Guard_RetirePerm_agree := Guard_RetirePerm_agree N sbs rls;
    base_spec.GuardedBlockInfo_agree := GuardedBlockInfo_agree N;
    base_spec.guard_deactivate_spec := guard_deactivate_spec N DISJ sbs rls;
    base_spec.guard_drop_spec := guard_drop_spec N DISJ sbs rls;
    base_spec.guard_drop_inactive_spec := guard_drop_inactive_spec N DISJ sbs rls;
    base_spec.rcu_domain_retire_spec := rcu_domain_retire_spec N DISJ sbs rls
      (guard_new_spec N DISJ sbs rls) (guard_activate_spec N DISJ sbs rls) (guard_drop_spec N DISJ sbs rls);
    base_spec.rcu_domain_do_reclamation_spec := rcu_domain_do_reclamation_spec N DISJ sbs rls;
    base_spec.SeenRetired_RetiredInfo := SeenRetired_RetiredInfo;
  |}.
