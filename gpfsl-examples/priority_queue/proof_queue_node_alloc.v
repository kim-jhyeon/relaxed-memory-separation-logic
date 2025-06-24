From gpfsl.examples Require Import sflib.

From iris.algebra Require Import auth gset gmap agree.
From iris.proofmode Require Import tactics.
From iris.base_logic.lib Require Import ghost_var ghost_map.

From gpfsl.base_logic Require Import meta_data.
From gpfsl.logic Require Import logatom atomics invariants.

From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples Require Import uniq_token map_seq loc_helper.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.priority_queue Require Import code_priority_queue spec_priority_queue proof_queue_def_lemma.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc reachability.

Local Instance frame_exist_instantiate_disabled :
  FrameInstantiateExistDisabled := {}.

Section proof_queue_node_alloc.
Context `{!noprolG Σ, !atomicG Σ, !queueG Σ}.

Local Notation iProp := (iProp Σ).
Local Notation vProp := (vProp Σ).

Implicit Types
  (γg γk γs γks γkn γr γl γls γkg γgl γp γw γa γgn γm γms γmw : gname) (lb ub keyv : Z) (l node : loc) (nodes : gset gname)
  (kS : gmap Z (gname * gname * (history queue_event) * omoT * list per_key_state)) (kM : gmap Z (gname * eView))
  (kN : gmap Z (gname * gname)) (LP : list loc) (LPN : gset loc)
  (E : history queue_event) (Ed : history unit) (El : history loc_event) (eVl : omo_event loc_event)
  (GL : list (gname * per_key_state)) (OL : list ((Z * (gname * gname * (history queue_event) * omoT * list per_key_state)) * (gname * gname)))
  (NG : gmap loc gname) (Glvl : list (gname * gname * gname)) (ML TL : nat).

Local Open Scope nat_scope.

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Lemma node_alloc_spec : node_alloc_spec'.
Proof.
  intros tid keyv TL. iIntros (Φ) "_ HΦ".
  wp_lam. wp_apply wp_new; [done|lia|done|].
  iIntros (n) "([†n|%] & n↦ & HMn & _ & _ & HMn₃ & _)"; [|lia].

  wp_let. wp_op. wp_apply wp_new; [done|lia|done|].
  iIntros (nxt) "([†nxt|%] & nxt↦ & _)"; [|lia].

  rewrite !own_loc_na_vec_cons. iDestruct "n↦" as "(n↦ & n₁↦ & n₂↦ & n₃↦ & _)".
  rewrite !shift_lblock_assoc /= shift_0.
  wp_pures. rewrite shift_0. wp_write.
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_write.
  wp_pures. rewrite -[Z.to_nat 2]/(2%nat). wp_write.
  wp_pures. rewrite -[Z.to_nat 3]/(3%nat). wp_write.

  (* Prepare loop invariant *)
  rewrite {3}(_: Z.to_nat (Z.of_nat TL + 1) = TL + 1); [|lia].
  have [v [EQv Hv]] : ∃ (v : nat), v = 0 ∧ repeat #☠ (TL + 1) = repeat #null v ++ repeat #☠ (TL + 1 - v).
  { exists 0. split; [done|]. rewrite /= Nat.sub_0_r. done. }
  have LEv : v ≤ TL + 1 by lia.
  rewrite (_: LitInt 0 = LitInt v); [|by rewrite EQv]. rewrite Hv. clear EQv Hv.

  iLöb as "IH" forall (v LEv) "nxt↦".
  wp_lam. wp_pures. destruct (le_lt_dec v TL) as [LE|LT]; last first.
  { have EQv : v = TL + 1 by lia. subst v.
    rewrite bool_decide_true; [|lia]. wp_pures.
    rewrite (_: TL + 1 - (TL + 1) = 0); [|lia]. simplify_list_eq.
    iApply ("HΦ" $! n nxt). iFrame. }

  rewrite bool_decide_false; [|lia]. wp_pures. rewrite (_: Z.to_nat (Z.of_nat v) = v); [|lia].
  rewrite own_loc_na_vec_app. iDestruct "nxt↦" as "[H1 H2]".
  rewrite repeat_length (_: TL + 1 - v = S (TL - v)); [|lia]. simpl.
  rewrite own_loc_na_vec_cons. iDestruct "H2" as "[nxt↦ H2]". wp_write.
  iCombine "nxt↦ H2" as "nxt↦". rewrite -own_loc_na_vec_cons.
  iCombine "H1 nxt↦" as "nxt↦".
  rewrite (_: (nxt >> v) = (nxt >> (length (repeat #null v)))); [|by rewrite repeat_length].
  rewrite -own_loc_na_vec_app
    (_: repeat #null v ++ #null :: repeat #☠ (TL - v) = repeat #null (v + 1) ++ repeat #☠ (TL + 1 - (v + 1))); last first.
  { rewrite (_: TL + 1 - (v + 1) = TL - v); [|lia]. rewrite repeat_app. simplify_list_eq. done. }

  wp_op. rewrite (_: (Z.of_nat v + 1 = Z.of_nat (v + 1))%Z); [|lia].
  iApply ("IH" $! (v + 1) with "[] HΦ †n n↦ n₁↦ n₂↦ n₃↦ HMn HMn₃ †nxt nxt↦").
  iPureIntro. lia.
Qed.

End proof_queue_node_alloc.
