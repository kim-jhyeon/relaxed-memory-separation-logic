From iris.algebra Require Import auth gset.
From iris.base_logic.lib Require Import invariants ghost_map ghost_var.
From iris.proofmode Require Import tactics.
From gpfsl Require Import proofmode notation.
From gpfsl.examples.smr Require Import spec_slot_bag_onat spec_retired_list.
From gpfsl.examples.smr.helpers Require Import map set.
From gpfsl.examples.smr.logic Require Import token2 coP_ghost_map epoch_history mono_nats ghost_vars reclamation dvcinv.
From gpfsl.examples.smr.rcu Require Import code base_spec base_proof_def_lemma.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc.
From iris.prelude Require Import prelude.
From gpfsl.logic Require Import logatom atomics invariants.

Set Printing Projections.

Section rcu_guard_seen_retired.
Context `{!noprolG Σ, !atomicG Σ, !rcuG Σ}.
Notation vProp := (vProp Σ).
Notation iProp := (iProp Σ).
Local Open Scope nat_scope.

Context (N : namespace) (DISJN : N ## histN).

Context (sbs : slot_bag_spec Σ) (rls : retired_list_spec Σ).

Implicit Types
  (γd γsb γrl γtok γinfo γptrs γrs γU γR γV γe_nums γc_a : gname)
  (γsg γfen γuniq γge γges γeh γgeh γav : gname)
  (* (ptr, size, cinv name, initial view) *)
  (info : gmap aid (loc * nat * gname * view))
  (ptrs : gmap loc aid)
  (size_a : nat)
  (sbvmap : gmap loc (list (option nat * view)))
  (slist : list loc)
  (rL : list (loc * nat * nat))
  (ehist ehistF gehist gehistF : list (gset positive))
  (retired unlinked : gset aid)
  (ty : smr.common.type Σ)
  (SG : list gname)
  (hfen : HistFence_type) (Hfen : list HistFence_type)
  (Vi_a : view)
  (MaV : gmap aid view)
  .

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Lemma Guard_seen_retired :
  Guard_seen_retired' N (BaseGuard N sbs rls) SeenRetired.
Proof.
  rewrite /Guard_seen_retired'. intros. rename H into aINrV. iIntros "G".
  iDestruct "G" as (??????????????????? g_slot g_si g_vs g_e g_ehistF g_gehistF)
    "(%Hγd & #D & g↦ & g₁↦ & †g & Slot & #⊒g_vs & #⊒g_vs_last & #GAS & %LASTg_vs & g_si=g_e & H)".
  iDestruct "H" as "(g_si↦γV & g_si'↦γV & eG & geG & #eGf & %EQrV & #geGf & H)".
  iDestruct "H" as "([%EQg_e %EQlen_g_gehistF] & BIGrV & Hγg & %DISJ_G_rV & Toks & Protected_G)".
  iPoseProof "D" as (?) "[⊒Vbrcu Inv]".

  iDestruct (big_sepS_elem_of with "BIGrV") as "H"; [exact aINrV|].
  iDestruct "H" as (Vb) "[⊒Vb a↪γav]".
  repeat iExists _. iFrame "⊒Vb a↪γav". done.
Qed.

End rcu_guard_seen_retired.
