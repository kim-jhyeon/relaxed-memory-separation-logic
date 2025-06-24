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

Section proof_queue_insert_next_set.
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

Lemma queue_insert_next_set_spec : queue_insert_next_set_spec'.
Proof.
  intros tid n nxt SL TL nvl svl. iIntros (LENnvl LeLENsvl Φ) "(n₁↦ & nxt↦ & SL↦) HΦ".

  (* Prepare loop invariant *)
  have [v [EQv Hv]] : ∃ (v : nat), v = 0 ∧ nvl = take v svl ++ drop v nvl.
  { exists 0. rewrite take_0 drop_0. simpl. done. }
  have LEv : v ≤ TL + 1 by lia.
  rewrite {1}Hv. rewrite (_: LitInt 0 = LitInt v); [|by subst v]. clear EQv Hv.

  iLöb as "IH" forall (v LEv) "nxt↦".
  wp_pures. destruct (le_lt_dec v TL) as [LE|LT]; last first.
  { have EQv : v = TL + 1 by lia. subst v. rewrite bool_decide_true; [|lia].
    rewrite drop_ge; [|lia]. simplify_list_eq.
    wp_pures. iApply "HΦ". iFrame. }

  rewrite bool_decide_false; [|lia].
  wp_pures. rewrite -[Z.to_nat 1]/(1%nat). wp_read.
  wp_pures. rewrite (_: Z.to_nat (Z.of_nat v) = v); [|lia].

  have [sv Hsv] : is_Some (svl !! v).
  { rewrite lookup_lt_is_Some. lia. }
  rewrite -{5}(take_drop v svl) own_loc_na_vec_app take_length Nat.min_l; [|lia].
  iDestruct "SL↦" as "[H SL↦]".
  erewrite drop_S; [|done]. rewrite own_loc_na_vec_cons.
  iDestruct "SL↦" as "[SL↦ H']". wp_read.
  iCombine "SL↦ H'" as "SL↦". rewrite -own_loc_na_vec_cons -drop_S; [|done].
  iCombine "H SL↦"as "SL↦".
  rewrite (_: (SL >> v) = (SL >> (length (take v svl)))); last first.
  { rewrite take_length Nat.min_l; [|lia]. done. }
  rewrite -own_loc_na_vec_app take_drop.

  have [nv Hnv] : is_Some (nvl !! v).
  { rewrite lookup_lt_is_Some. lia. }
  rewrite own_loc_na_vec_app. iDestruct "nxt↦" as "[H nxt↦]".
  erewrite drop_S; [|done]. rewrite own_loc_na_vec_cons.
  iDestruct "nxt↦" as "[nxt↦ H']". rewrite take_length Nat.min_l; [|lia]. wp_write.
  iCombine "nxt↦ H'" as "nxt↦". rewrite -own_loc_na_vec_cons.
  iCombine "H nxt↦" as "nxt↦".
  rewrite (_: (nxt >> v) = (nxt >> (length (take v svl)))); last first.
  { rewrite take_length Nat.min_l; [|lia]. done. }
  rewrite -own_loc_na_vec_app
    (_: take v svl ++ sv :: drop (S v) nvl = take (v + 1) svl ++ drop (v + 1) nvl); last first.
  { rewrite (_: v + 1 = S v); [|lia]. erewrite take_S_r; [|done]. simplify_list_eq. done. }

  wp_op. rewrite (_: (Z.of_nat v + 1 = Z.of_nat (v + 1))%Z); [|lia].
  iApply ("IH" $! (v + 1) with "[] n₁↦ SL↦ HΦ nxt↦"). iPureIntro. lia.
Qed.

End proof_queue_insert_next_set.
