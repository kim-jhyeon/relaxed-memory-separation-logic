From iris.algebra Require Import auth gset.
From iris.base_logic.lib Require Import invariants ghost_map ghost_var.
From iris.proofmode Require Import tactics.
From gpfsl Require Import proofmode notation.
From gpfsl.examples.smr Require Import spec_slot_bag_onat spec_retired_list.
From gpfsl.examples.smr.helpers Require Import map set.
From gpfsl.examples.smr.logic Require Import token2 coP_ghost_map epoch_history mono_nats ghost_vars reclamation dvcinv.
From gpfsl.examples.smr.rcu Require Import code base_spec.
From gpfsl.examples.logic Require Import mono_list.
From gpfsl.examples.omo Require Import omo omo_preds append_only_loc.
From iris.prelude Require Import prelude.
From gpfsl.logic Require Import logatom atomics invariants.

Set Printing Projections.

(* Type of states synchronized by SC fence, appearing in the SC protocol (§4.2) *)
Record HistFence_type :=
  mkHistFence {
    (* Observation of global epoch message *)
    ge_no : nat;
    (* Observation of slot operation *)
    slot_obs : gmap nat (list (option nat * view));
  }.
Global Instance HistFence_type_inhabited : Inhabited HistFence_type := populate (mkHistFence inhabitant inhabitant).
Global Instance HistFence_type_dec_eq : EqDecision HistFence_type.
Proof. solve_decision. Qed.
Global Instance HistFence_type_countable : Countable HistFence_type.
Proof.
  apply (inj_countable'
    (λ o, encode (o.(ge_no), o.(slot_obs)))
    (λ x,
        match decode x with
        | Some x => mkHistFence x.1 x.2
        | None => inhabitant
        end)).
  intros x. rewrite decode_encode. simpl. destruct x. done.
Qed.

Class rcuG Σ := RCUG {
  #[global] rcu_reclamationG :: reclamationG Σ;
  (* retired pointers in each epoch; events registered in each epoch *)
  #[global] rcu_epoch_historyG :: epoch_historyG Σ;
  (* used for registered xid set, retired aid set *)
  #[global] rcu_id_setG :: ghost_varG Σ (gset positive);
  (* pointers protected in the current CS *)
  #[global] rcu_protected_ptrsG :: ghost_mapG Σ loc aid;
  #[global] rcu_mono_natsG :: mono_natsG Σ;
  (* γR (reclaimed), γU (retired) flags *)
  #[global] rcu_ghost_varsG :: ghost_varsG Σ bool;
  (* γV *)
  #[global] rcu_ghost_vars2G :: ghost_vars2G Σ bool;
  (* Fence history *)
  #[global] rcu_fence_histG :: mono_listG HistFence_type Σ;
  (* append_only_loc for global epoch location *)
  #[global] rcu_omoG :: omoGeneralG Σ;
  #[global] rcu_aolG :: appendOnlyLocG Σ;
  (* γav *)
  #[global] rcu_xid_viewG :: ghost_mapG Σ aid view;
}.

Definition rcuΣ : gFunctors :=
  #[ reclamationΣ
   ; epoch_historyΣ
   ; ghost_varΣ (gset positive)
   ; ghost_mapΣ loc aid
   ; mono_natsΣ
   ; ghost_varsΣ bool
   ; ghost_vars2Σ bool
   ; mono_listΣ HistFence_type
   ; omoGeneralΣ
   ; appendOnlyLocΣ
   ; ghost_mapΣ aid view
   ].

Global Instance subG_rcuΣ Σ :
  subG rcuΣ Σ → rcuG Σ.
Proof. solve_inG. Qed.

Section rcu_def_lemma.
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

Definition rcu_invN := N .@ "inv".
Definition rcu_xchgN := N .@ "xchg".
Definition rcu_ptrN := N .@ "ptr".
Definition rcu_slotN := N .@ "slot".
Definition rcu_rlistN := N .@ "rlist".

Local Hint Extern 100 (Persistent (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Timeless (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

Local Hint Extern 100 (Objective (match ?x with _ => _ end)) =>
  destruct x : typeclass_instances.

(* Explanation to important ghost resources used in the invariant

  - epoch_history_guard γeh e si (defined in `gpfsl-examples/smr/logic/epoch_history.v`):
      This resource stores a thread view of a thread holding the `si`th guard
      at an epoch `e`. This view is updated whenever a new retire event is created
      by `rcu_domain_retire_spec` rule.

  - epoch_history_guard γgeh e si (defined in `gpfsl-examples/smr/logic/epoch_history.v`):
      This is similar to the previous one, but it is updated whenever the
      thread applies `Guard_acc` rule to access the protected resource.

  - epoch_history_guards γeh e gcnt, epoch_history_guards γgeh e gcnt (defined in `gpfsl-examples/smr/logic/epoch_history.v`):
      These assert that the number of guards in epoch `e` is `gcnt`.

  - epoch_history_auth γeh ehist (defined in `gpfsl-examples/smr/logic/epoch_history.v`):
      This remembers the collection of entire *retire* event in `ehist`. `ehist`
      has the type `list (gset positive)`, where each `i`th entry in the list
      represents the collection of the retire event generated in `i`th epoch.

      Note that `fold_hist` is a function that takes `ehist` as an input and
      returns the union of all entries in the list `ehist`.

  - epoch_history_auth γgeh gehist (defined in `gpfsl-examples/smr/logic/epoch_history.v`):
      This is similar to the previous one, but it remembers the collection of
      entire *guard access events* instead of the retire event.

  - epoch_history_finalized γeh ehistF, epoch_history_finalized γgeh gehistF (defined in `gpfsl-examples/smr/logic/epoch_history.v`):
      These predicates assert that (1) `ehistF` (or `gehistF`) contains all events
      from the *finalized* epochs, and (2) all events in `ehistF` (or `gehistF`,
      respectively) have been observed. They model the concept of *finalized*
      epochs in the epoch-based RCU algorithm. A finalized epoch is one in which
      no additional guards can be activated. In the epoch-based RCU, all epochs up
      to `ge-2` (`ge`: global epoch) are considered finalized.

  - epoch_event_info γeh i P, epoch_event_info γgeh i P (defined in `gpfsl-examples/smr/logic/epoch_history.v`):
      These predicates assert that we can get a persistent resource `P` once we
      observe the event `i`. This idea is expressed in the rule
      `epoch_history_finalized_acc` (in `gpfsl-examples/smr/logic/epoch_history.v`)
      which allows us to get `P` when the event `i` is in a finalized epoch.

  - ⎡ (E1,E2) ↦P2[γV] b ⎤ (defined in `gpfsl-examples/smr/logic/ghost_vars.v`):
      This is a stronger version of the Iris's original *ghost variables*
      (`ghost_var`) for storing a logical value used in the proof. In the RCU
      proof, this resource asserts that every guard (with its ID `si` ∈ `E2`) is
      active (b=true) or inactive (b=false) in each epoch `e` ∈ `E1`.

      Note that this resource is a special case of ⎡ (E1,E2) ↦P2[γV]{q} b ⎤ when q=1
      which asserts a shared ownership of the resource by `q` (0 < q ≤ 1).

      Note that there are some functions for constructing the sets `E1` and `E2`,
      which are defined in `gpfsl-examples/smr/logic/token2.v`.
      * `sids_to` = λ s, { 0, 1, ..., s-1 }
      * `sids_from` = λ s, { s, s+1, ... }

  - ⎡ E ↦P[γU] b ⎤ (defined in `gpfsl-examples/smr/logic/ghost_vars.v`):
      As in the previous case, this is also a stronger version of the ghost
      variables. In this proof, this resource means that every location (with
      allocation ID in `E`) is either unlinked (b=true) or not unlinked (b=false).

      Note that ⎡ a ↦p[γU] b ⎤ is a special case of this resource when E={a}.

      Note that this resource is a special case of ⎡ E ↦P[γU]{q} b ⎤ when q=1
      which asserts a shared ownership of the resource by `q` (0 < q ≤ 1).

  - ⎡ E ↦P[γR] b ⎤ (defined in `gpfsl-examples/smr/logic/ghost_vars.v`):
      In this proof, this resource means that every location (with allocation ID in `E`)
      has been retired (b=true) or not (b=false).

  - ⎡ mono_nats_auth γe_nums E q e ⎤, ⎡ mono_nats_lb γe_nums E e' ⎤ (defined in `gpfsl-examples/smr/logic/mono_nats.v`):
      This is a stronger version of the original `mono_nat` resource for
      storing a natural number which can only be increased. Thus, the persistent
      snapshot `mono_nats_lb` from `mono_nats_auth` ensures `e' ≤ e`.

      In this proof, `mono_nats_auth` means that each guard (with its ID `si` ∈ `E`)
      will not be activated at old epochs (< e) anymore.

  - dvcinv, dvcinv_tok, dvcinv_acc_auth, dvcinv_seen_acq (defined in `gpfsl-examples/smr/logic/dvcinv.v`):
      `dvcinv` is the *view-dependent cancellable invariant*, a variant of
      cancellable invariants designed for RMC (https://doi.org/10.1145/3371102).
      `dvcinv_tok` is a permission token used to access the invariant (see the
      `dvcinv_acc` rule), and it can be freely split or merged (see the
      `dvcinv_tok_fractional` rule). `dvcinv_acc_auth` maintains a record of all
      invariant-access events. Each time the invariant is accessed, a new event is
      generated. The corresponding `dvcinv_seen_acq` resource for that event
      tracks the thread view of the accessing thread. To cancel the invariant and
      retrieve the internal resources, we must provide: (1) full ownership of
      `dvcinv_tok`, to prevent any further accesses, and (2) the `dvcinv_seen_acq`
      resources for all generated events, ensuring synchronization with all prior
      accesses.

      In our RCU proof, we use `dvcinv` (i.e., `ResourceCInv` defined in
      `gpfsl-examples/smr/logic/reclamation.v`) to protect the block resource (`ty.(ty_res)`).

  - ⎡ coP_ghost_map_auth γptrs 1 ptrs ⎤, ⎡ l ↪c[γptrs]{E} a ⎤ (defined in `gpfsl-examples/smr/logic/coP_ghost_map.v`):
      ⎡ coP_ghost_map_auth γptrs 1 ptrs ⎤ asserts an authoritative ownership of
      a map `ptrs`, where each mapping `l ↦ a` in the `ptrs` means that the latest
      allocation ID for the memory location `l` is `a`. ⎡ l ↪c[γptrs]{E} a ⎤ is a
      fractional ownership (with fraction `E`) that ensures `l ↦ a` is in the `ptrs`.

  - Exchanges, toks (defined in `reclamation.v` and `token2.v` under `gpfsl-examples/smr/logic/`):
      `Exchanges` implements the *exchanges* mechanism described in
      https://doi.org/10.1145/2737924.2737992 (§5.1), which allows conversion
      between different types of tokens. In our example, we exchange between
      `stok` (singleton set version of `toks`) and `dvcinv_tok`, as specified by
      the `exchange_get_ptr` and `exchange_return_ptr` rules.

  - ⎡ ghost_map_auth γinfo q info ⎤, ⎡ a ↪[γinfo]□ (l, size_a, γc_a, Vi_a) ⎤ (defined in the Iris standard library):
      ⎡ ghost_map_auth γinfo q info ⎤ asserts an authoritative ownership of a
      map `info` which stores basic information on each allocation ID `a`.
      Specifically, each mapping `a ↦ (l, size_a, γc_a, Vi_a)` in `info` denotes
      (1) `l` is the memory location corresponding to `a`, (2) `size_a` is the size of
      memory block, (3) `γc_a` is a unique identifier to the cancellable invariant
      storing the protected resource, and (4) `Vi_a` is the *initial view* of `a`
      which is the thread view when registering this location `l` by `RcuDomain_register`.

      ⎡ a ↪[γinfo]□ (l, size_a, γc_a, Vi_a) ⎤ is a persistent resource which asserts
      the existence of the mapping `a ↦ (l, size_a, γc_a, Vi_a)` in `info`.

  - ⎡ ghost_var γrs q R ⎤ (defined in the Iris standard library):
      This is a ghost variable used to assert that the `R` in the `RcuAuth` is
      the same as the `R` in the main invariant (`RcuDomainInternal`).

  - ⎡ ghost_map_auth γav 1 MaV ⎤, ⎡ a ↪[γav]□ Vb ⎤ (defined in the Iris standard library):
      ⎡ ghost_map_auth γav 1 MaV ⎤ asserts an authoritative ownership of a map
      `MaV` where `a ↦ Vb` in the map means that `Vb` is the thread view of a
      thread who retired the node with allocation ID `a`. ⎡ a ↪[γav]□ Vb ⎤ is a
      persistent resource which asserts the existence of the mapping `a ↦ Vb` in
      the `MaV`.
*)

(* `sbs` and `rls` are specifications of two internal data structures used in RCU.
   Detailed explanations of their predicates can be found in their respective
   specification files.

   - `sbs` is a specification of the *slot bag* data structure, which is a
     collection of slots used to store a local epoch for each guard. This
     corresponds to the `LOCALS` variable in Algorithm 2 of the paper.

     + Code: gpfsl-examples/smr/code_slot_bag_onat.v
     + Specification: gpfsl-examples/smr/spec_slot_bag_onat.v
     + Proof: gpfsl-examples/smr/proof_slot_bag_onat.v

   - `rls` is a specification of the *retired list* data structure, which holds
     nodes that have been retired but not yet deallocated. This corresponds to
     the `RETIRED` variable in Algorithm 2 of the paper.

     + Code: gpfsl-examples/smr/code_retired_list.v
     + Specification: gpfsl-examples/smr/spec_retired_list.v
     + Proof: gpfsl-examples/smr/proof_retired_list.v
*)

(* Invariant on the view `Vb` on which the `epoch_history_guard` resources hold *)
Definition GuardViewInv γsb lBag si slot Vb e : vProp :=
    (* Case 1: This slot has never been activated on the epoch `e`. Thus Vb = ∅ *)
    ⌜ Vb = ∅ ⌝
  ∨ (* Case 2: Vb is the release view of guard activity at epoch `e` *)
    (∃ vs, (∃ Vb, @{Vb} sbs.(SeenSlot) γsb lBag slot si vs) ∗
    ⌜ ∃ i, vs.*1 !! i = Some (Some e) ∧ vs !! (S i) = Some (None, Vb) ⌝)
  .

(* `epoch_history_guard` resources for finalized epochs (i.e., epochs up to `ge-2` where `ge` is the current global epoch) *)
Definition GE_minus_2_et_al_inner γsb γeh γgeh lBag e si slot : vProp :=
  ∃ Vb, @{Vb} (epoch_history_guard γeh e si ∗ epoch_history_guard γgeh e si) ∗
    GuardViewInv γsb lBag si slot Vb e.

(* Ghost resources for the finalized epochs *)
Definition GE_minus_2_et_al γsb γV γeh γgeh lBag ge slist : vProp :=
  (* `false` here means all guards are **not** activated at the finalized epochs *)
  (* Note that `slist` is the list of slot location where each slot contains the information of the corresponding guard.
     Hence, ⎡ (_,sids_from (length slist)) ↦P2[γV] false ⎤ means that unallocated guards are not activated yet,
     and ⎡ (_, sids_to (length slist)) ↦P2[γV] false ⎤ means that allocated guards are also not activated *)
  ⎡ (sids_to (ge-1),sids_from (length slist)) ↦P2[γV] false ⎤ ∗
  ⎡ (sids_to (ge-1),sids_to (length slist)) ↦P2[γV]{ 1/2 } false ⎤ ∗

  (* Guards will never be activated at the finalized epochs anymore,
     so `epoch_history_guard` resources are stored here in the main invariant *)
  [∗ list] e ∈ seq 0 (ge-1),
    epoch_history_guards γeh e (length slist) ∗
    epoch_history_guards γgeh e (length slist) ∗
    [∗ list] si↦slot ∈ slist, GE_minus_2_et_al_inner γsb γeh γgeh lBag e si slot.

(* `epoch_history_guard` resources for unfinalized epochs (i.e., epochs `ge` and `ge-1` where `ge` is the current global epoch) *)
Definition GE_minus_inner γsb γV γeh γgeh γe_nums lBag e sbvmap si slot : vProp :=
  ∃ (Aflag : bool),
    (* `Aflag`: Is `si`th guard active at the epoch `e`? *)
    ⎡ (sid e,sid si) ↦p2[γV]{ 1/2 } Aflag ⎤ ∗
    match Aflag with
    | true => (* Guard is active at epoch `e` *)
        ∃ vs, ⌜ sbvmap !! slot = Some vs ∧ last vs.*1 = Some (Some e) ⌝ ∗
          ⎡ mono_nats_auth γe_nums {[sid si]} (1/2) e ⎤ (* `si`th guard is active at epoch `e` *)
    | false => (* Guard is not active at epoch `e` *)
        (* Since the guard is inactive, `epoch_history_guard` resources are kept here in the main invariant *)
        ∃ Vb, @{Vb} (epoch_history_guard γeh e si ∗ epoch_history_guard γgeh e si) ∗
          GuardViewInv γsb lBag si slot Vb e
    end.

(* Ghost resources for unfinalized epochs *)
Definition GE_minus γsb γV γeh γgeh γe_nums lBag e slist sbvmap : vProp :=
  (* Unallocated guards are not activated yet *)
  ⎡ ({[sid e]},sids_from (length slist)) ↦P2[γV] false ⎤ ∗
  (* Asserts that there are total `length slist` number of allocated guards *)
  epoch_history_guards γeh e (length slist) ∗
  epoch_history_guards γgeh e (length slist) ∗
  (* Collection of `epoch_history_guard` resources if they are not activated *)
  [∗ list] si ↦ slot ∈ slist,
    GE_minus_inner γsb γV γeh γgeh γe_nums lBag e sbvmap si slot.

(* Ghost resources for each epoch *)
Definition GhostEpochInformations γsb γV γeh γgeh γe_nums lBag ge slist sbvmap : vProp :=
  (* Ghost resources for finalized epochs *)
  GE_minus_2_et_al γsb γV γeh γgeh lBag ge slist ∗
  (* Ghost resources for epoch `ge-1` *)
  GE_minus γsb γV γeh γgeh γe_nums lBag (ge - 1) slist sbvmap ∗
  (* Ghost resources for epoch `ge` *)
  GE_minus γsb γV γeh γgeh γe_nums lBag ge slist sbvmap ∗
  (* Guards are not activated at future epochs (> ge) *)
  ⎡ (sids_from (ge + 1),sids_to (length slist)) ↦P2[γV]{ 1/2 } false ⎤ ∗
  ⎡ (sids_from (ge + 1),sids_from (length slist)) ↦P2[γV] false ⎤.

(* Invariant on the resources for each allocation ID that track whether it is retired or not *)
(* Note that `info` is a mapping whose domain is the set of all allocation IDs *)
Definition UnlinkFlags γU info ehist : vProp :=
  (* Unissued allocation IDs are not retired by default *)
  ⎡ (⊤ ∖ gset_to_coPset (dom info)) ↦P[γU] false ⎤ ∗

  (* Each allocation ID `a` in `info` is retired
    iff its retired event is in the `ehist` (tracked by `epoch_history_auth` resource) *)
  [∗ map] a ↦ info_i ∈ info, ∃ (U : bool),
    ⎡ a ↦p[γU]{1/2} U ⎤ ∗
    let retired := fold_hist ehist in
    ⌜ U ↔ a ∈ retired ⌝
  .

(* Invariant on the messages (i.e., values) written to `si`th slot so far *)
Definition SlotMsgInv γfen (si : nat) (vs : list (option nat * view)) : vProp :=
  (* `x1`, `x2` are two adjacent messages in the `si`th slot *)
  [∗ list] gen↦x1; x2 ∈ take (length vs - 1) vs; drop 1 vs,
    ∃ v1 v2 V1 V2,
      ⌜ x1 = (v1, V1) ∧ x2 = (v2, V2) ⌝ ∗
      match v2 with
      | Some _ => emp
      | None =>
          match v1 with
          | Some v1' =>
              (* Activated in `x1`, deactivated in `x2` *)
              (* So, validation must have succeeded between these messages *)
              ∃ fen_idx hfen,
                ⎡ mono_list_idx_own γfen fen_idx hfen ⎤ ∗
                ⌜ (* Guard observed a global epoch message with value at most `v1'`
                     to succeed in validating epoch `v1'` *)
                  hfen.(ge_no) ≤ v1'
                  (* Guard has released an observation of `x1` (at index `gen`) by the fence *)
                ∧ (∃ vs', hfen.(slot_obs) !! si = Some vs' ∧ length vs' = (gen + 1)%nat) ⌝
          | None => emp
          end
      end.

Definition SlotInfosInner γV γtok γeh γe_nums γfen sbvmap ge reclaimable si slot : vProp :=
  ∃ vs ep (Aflag : bool),
    (* Invariants on the messages written to `si`th slot *)
    ⌜ sbvmap !! slot = Some vs ∧ vs ≠ []
      (* 1. Views only increase *)
    ∧ (∀ i j Vi Vj, vs.*2 !! i = Some Vi → vs.*2 !! j = Some Vj → i ≤ j → Vi ⊑ Vj)
      (* 2. Epoch numbers only increase *)
    ∧ (∀ i j ei ej, vs.*1 !! i = Some (Some ei) → vs.*1 !! j = Some (Some ej) → i ≤ j → ei ≤ ej)
      (* 3. Epoch numbers are bounded by `ge` *)
    ∧ (∀ i e, vs.*1 !! i = Some (Some e) → e ≤ ge) ⌝ ∗

    (* 4. Connection with validation result *)
    SlotMsgInv γfen si vs ∗

    (* `Aflag`: Is `si`th guard active at the epoch `ep`? *)
    ⎡ (⊤ ∖ {[ep]},{[sid si]}) ↦P2[γV]{ 1/2/2 } false ⎤ ∗
    ⎡ (ep,sid si) ↦p2[γV]{ 1/2/2 } Aflag ⎤ ∗

    match Aflag with
    | true => (* Guard is active *)
        ∃ ehistF fen_idx hfen,
          let finalized := gset_to_coPset (fold_hist ehistF) in
          let e : nat := length ehistF + 1 in
          (* `ehistF` is a collection of retired allocation IDs in a finalized epoch *)
          (∃ Vb, @{Vb} epoch_history_finalized γeh ehistF) ∗
          (* This guard cannot protect an access to finalized allocation,
             so access permission (`toks`) for finalized allocations are kept here in the main invariant *)
          ⎡ toks γtok (finalized ∖ reclaimable) {[sid si]} ⎤ ∗
          (* Guard is activated at the epoch `e` (= ep) *)
          ⎡ mono_nats_auth γe_nums {[sid si]} (1/2/2) e ⎤ ∗
          (* Activation message was released by `fen_idx`th fence *)
          ⎡ mono_list_idx_own γfen fen_idx hfen ⎤ ∗
          (* Pure conditions *)
          ⌜ last vs.*1 = Some (Some e) ∧ ep = sid e (* Basic agreements *)
          ∧ hfen.(slot_obs) !! si = Some vs (* Guard has released observation of `vs` via fence *)
          ∧ hfen.(ge_no) = e ⌝ (* Guard has released observation of global epoch `e` via fence *)
    | false => (* Guard is inactive *)
        ⎡ toks γtok (⊤ ∖ reclaimable) {[sid si]} ⎤ ∗
        ∃ ge', ⌜ ge - 1 ≤ ge' ≤ ge ⌝ ∗
          (* For inactive slot, its epoch number is equal to `ge` only when
             it is guaranteed to read `ge`. Otherwise, it should be `ge - 1` *)
          ⎡ mono_nats_auth γe_nums {[sid si]} 1 ge' ⎤ ∗

            (* Case 1: if current guard has previously read `ge`, then `ge' = ge` should hold *)
          ( (⌜ (∃ i, vs.*1 !! i = Some (Some ge)) ∧ ge' = ge ⌝)
          ∨ (* Case 2: if `may_advance` from `ge` was successful, then `ge'` = ge` should hold *)
            (∃ fen_idx hfen,
              ⎡ mono_list_idx_own γfen fen_idx hfen ⎤ ∗
              ⌜ hfen.(ge_no) = ge
              ∧ (∀ vs', hfen.(slot_obs) !! si = Some vs' →
                  ∃ i, length vs' - 1 ≤ i ∧ (vs.*1 !! i = Some None ∨ vs.*1 !! i = Some (Some ge))) ⌝)
          ∨ (* Case 3: otherwise, `ge' = ge - 1` *)
            (⌜ ge' = ge - 1 ⌝))
    end.

(* Invariant on each slot *)
Definition SlotInfos γV γtok γeh γe_nums γfen slist sbvmap ge : vProp :=
  ∃ reclaimable,
    (* `reclaimable`: set of reclaimable allocation IDs *)
    (* This is defined as set of allocation IDs which are retired at an finalized epoch *)
    (∃ Vb ehistF, @{Vb} epoch_history_finalized γeh ehistF ∗
      ⌜ ge - 2 ≤ length ehistF ∧ reclaimable = gset_to_coPset (fold_hist (take (ge - 2) ehistF)) ⌝) ∗

    (* No guard cannot be activated at an old epoch < ge-2 *)
    ⎡ mono_nats_lb γe_nums ⊤ (ge - 1) ⎤ ∗

    (* Resources for unallocated slots *)
    (∃ ge', ⌜ ge - 1 ≤ ge' ≤ ge ⌝ ∗
      ⎡ mono_nats_auth γe_nums (sids_from (length slist)) 1 ge' ⎤ ∗
      ( (∃ fen_idx hfen,
          ⎡ mono_list_idx_own γfen fen_idx hfen ⎤ ∗
          ⌜ hfen.(ge_no) = ge ⌝)
      ∨ ⌜ ge' = ge - 1 ⌝)) ∗
    ⎡ toks γtok (⊤ ∖ reclaimable) (sids_from (length slist)) ⎤ ∗

    (* Invariant on all allocated slots *)
    [∗ list] si ↦slot ∈ slist,
      SlotInfosInner γV γtok γeh γe_nums γfen sbvmap ge reclaimable si slot.

(* Invariant on resources that track the reclaim status of each allocation ID *)
Definition ReclaimInfo γR γtok γeh info ge : vProp :=
  ∃ reclaimable reclaimed,
    (* `reclaimable`: set of reclaimable allocation IDs *)
    (* This is defined as set of allocation IDs which are retired at an finalized epoch *)
    (∃ Vb ehistF, @{Vb} epoch_history_finalized γeh ehistF ∗
      ⌜ ge - 2 ≤ length ehistF ∧ reclaimable = gset_to_coPset (fold_hist (take (ge - 2) ehistF)) ⌝) ∗

    (* `reclaimed`: set of allocation IDs that were already reclaimed (i.e., freed) *)
    (* Note that `reclaimed ⊆ reclaimable` holds in reality, but we don't need to explicitly state it in the invariant *)
    ⎡ (gset_to_coPset reclaimed) ↦P[γR]{1/2} true ⎤ ∗
    (* Allocation IDs not in `reclaimed` are indeed not reclaimed yet *)
    ⎡ (gset_to_coPset (dom info ∖ reclaimed)) ↦P[γR]{1/2} false ⎤ ∗
    (* Unissued allocation IDs are not reclaimed by default *)
    ⎡ (⊤ ∖ gset_to_coPset (dom info)) ↦P[γR] false ⎤ ∗
    (* Reclaimable nodes are not accessible by any thread, so access tokens (`toks`) are kept here in the main invariant *)
    (* Note that `toks` for already reclaimed nodes do not exist *)
    ⎡ toks γtok (reclaimable ∖ (gset_to_coPset reclaimed)) ⊤ ⎤.

(* Definition of `RetirePerm` in the base specification (`gpfsl-examples/smr/rcu/base_spec.v`) *)
Definition RetirePerm γd (a : gname) : vProp :=
  ∃ γsb γrl γtok γinfo γptrs γeh γgeh γrs γU γV γR γe_nums γfen γge γges γav (d lBag rList : loc) (l : loc) size_a γc_a Vi_a,
    ⌜ γd = encode (γsb, γrl, γtok, γinfo, γptrs, γeh, γgeh, γrs,
                    γU, γV, γR, γe_nums, γfen, γge, γges, γav, d, lBag, rList) ⌝ ∗
    (* `rsid`: initialization event of `dvcinv` that contains the physical resource for the allocation ID `a` *)
    dvcinv_tok γc_a {[rsid]} ∗
    ⎡ a ↪[γinfo]□ (l, size_a, γc_a, Vi_a) ⎤ ∗
    (* Current allocation ID for the memory location `l` is `a` *)
    ⎡ l ↪c[γptrs]{{[rsid]}} a ⎤ ∗
    (* `a` is not retired yet *)
    ⎡ a ↦p[γU]{1/2} false ⎤ ∗
    (* `a` is not reclaimed yet *)
    ⎡ a ↦p[γR]{1/2} false ⎤.

(* This is created from `RetirePerm` when retiring the node `a` by the rule `rcu_domain_retire_spec` *)
Definition Retired γinfo γptrs γU γR (l : loc) (size_a : nat) (a : aid) : vProp :=
  ∃ γc_a Vi_a,
    dvcinv_tok γc_a {[rsid]} ∗
    ⎡ a ↪[γinfo]□ (l, size_a, γc_a, Vi_a) ⎤ ∗
    (* Current allocation ID for the memory location `l` is `a` *)
    ⎡ l ↪c[γptrs]{{[rsid]}} a ⎤ ∗
    (* `a` is retired *)
    ⎡ a ↦p[γU]{1/2} true ⎤ ∗
    (* `a` is not reclaimed yet *)
    ⎡ a ↦p[γR]{1/2} false ⎤.

(* Definition of `BlockInfo` in the base specification (`gpfsl-examples/smr/rcu/base_spec.v`) *)
Definition BlockInfo γd (l : loc) (a : aid) ty : vProp :=
  ∃ γsb γrl γtok γinfo γptrs γeh γgeh γrs γU γV γR γe_nums γfen γge γges γav (d lBag rList : loc) γc_a Vi_a,
    ⌜ γd = encode (γsb, γrl, γtok, γinfo, γptrs, γeh, γgeh, γrs,
                    γU, γV, γR, γe_nums, γfen, γge, γges, γav, d, lBag, rList) ⌝ ∗
    ⎡ a ↪[γinfo]□ (l, ty.(ty_size), γc_a, Vi_a) ⎤ ∗ ⊒Vi_a ∗
    Exchanges rcu_xchgN γtok γptrs l a γc_a ∗
    ResourceCInv rcu_ptrN l a γc_a ty.

(* Definition of `BaseGuardedBlockInfo` in the base specification (`gpfsl-examples/smr/rcu/base_spec.v`) *)
Definition BaseGuardedBlockInfo γd γg (l : loc) (a : aid) ty : vProp :=
  BlockInfo γd l a ty ∗ ⎡ l ↪[γg]□ a ⎤.

(* Definition of `RcuAuth` in the base specification (`gpfsl-examples/smr/rcu/base_spec.v`) *)
Definition RcuAuth γd (R : gset aid) : vProp :=
  ⎡ ∃ γsb γrl γtok γinfo γptrs γeh γgeh γrs γU γV γR γe_nums γfen γge γges γav (d lBag rList : loc) info,
    ⌜ γd = encode (γsb, γrl, γtok, γinfo, γptrs, γeh, γgeh, γrs,
                    γU, γV, γR, γe_nums, γfen, γge, γges, γav, d, lBag, rList) ⌝ ∗
    ghost_map_auth γinfo (1/2) info ∗
    ghost_var γrs (1/2) R ⎤.

(* Invariant on the global epoch messages *)
Definition GlobalEpochMsgInv γsb γge γeh γgeh γfen lBag (es : list nat) : vProp :=
  [∗ list] gen↦e ∈ es,
    ∃ (eV : omo_event loc_event) Vm ehistF gehistF,
      OmoEinfo γge e eV ∗

      (* Observation of finalized events can be obtained by
         reading global epoch with acquire ordering *)
      @{Vm} (epoch_history_finalized γeh ehistF ∗
             epoch_history_finalized γgeh gehistF) ∗

      (* Global epoch can be advanced only after a successful `may_advance` execution *)
      match gen with
      | 0 => emp
      | S _ =>
          ∃ fen_idx hfen,
            ⎡ mono_list_idx_own γfen fen_idx hfen ⎤ ∗

            (* Read previous global epoch message before SC fence *)
            ⌜ hfen.(ge_no) = (gen + 2)%nat ⌝ ∗

            (* ***Slots were either inactive or at the latest epoch*** *)
            (∀ si vs, ⌜ hfen.(slot_obs) !! si = Some vs ⌝ -∗
                ∃ vs' i,
                  (∃ slot Vb, @{Vb} sbs.(SeenSlot) γsb lBag slot si vs') ∗
                  ⌜ length vs - 1 ≤ i
                  ∧ (vs'.*1 !! i = Some None ∨ vs'.*1 !! i = Some (Some (gen + 2)%nat)) ⌝)
      end ∗

      ⌜ loc_event_msg eV.(omo_event.type) = (#(gen + 3)%nat, Vm)
      ∧ length ehistF = (gen + 2)%nat ∧ length gehistF = (gen + 2)%nat ⌝.

(* Assertion of an observation of a state `hfen` of SC protocol *)
(* Corresponds `Seen` predicate in the SC protocol (§4.2 in the paper) *)
Definition Seen γsb γge γges (lBag : loc) hfen : vProp :=
  (* 1. Observation of global epoch message (by `try_advance`) *)
  (∃ omo eidx e,
    OmoSnapOmo γge γges omo ∗ OmoEview γge {[e]} ∗
    ⌜ lookup_omo omo eidx = Some e ∧ gen_of eidx = (hfen.(ge_no) - 3)%nat ⌝) ∗

  (* 2. Observation of slot message *)
  [∗ map] si↦vs ∈ hfen.(slot_obs),
    ∃ slot,
      sbs.(SeenSlot) γsb lBag slot si vs.

(* Collection of resources under sc modality in fence history *)
Definition HistFenceRes γsb γge γges (lBag : loc) Hfen : vProp :=
  [∗ list] hfen ∈ Hfen,
    ⌜ (3 ≤ hfen.(ge_no))%nat ⌝ ∗
    <sc> Seen γsb γge γges lBag hfen.

(* Monotonicity of resources in fence history *)
Definition HistFenceMono γfen Hfen : vProp :=
  [∗ list] gen↦hfen ∈ Hfen,
    ∃ Hfen',
      ⎡ mono_list_lb_own γfen Hfen' ⎤ ∗
      ⌜ gen ≤ length Hfen'
      ∧ ∀ i hfen',
          Hfen' !! i = Some hfen' → i < gen →
          (* Epoch number observation increases *)
          hfen'.(ge_no) ≤ hfen.(ge_no) ∧
          (* Slot observation of newer fence includes older fence *)
          (∀ si vs', hfen'.(slot_obs) !! si = Some vs' →
              ∃ vs, hfen.(slot_obs) !! si = Some vs ∧ vs' `prefix_of` vs) ⌝.

(* SC history assertion *)
Definition ScHist γfen γsb γge γges lBag Hfen : vProp :=
  (* Authoritative ownership of the list `Hfen` *)
  ⎡ mono_list_auth_own γfen 1 Hfen ⎤ ∗
  (* `Hfen` is sorted in the increasing order of states *)
  HistFenceMono γfen Hfen ∗
  (* Observation of each state in `Hfen` under SC modality `<sc>` *)
  HistFenceRes γsb γge γges lBag Hfen.

(* View-dependent resources for each alive pointers.
  Hold at initial view `Vi_a` *)
Definition AllPtrsSeenInit γtok γptrs (l : loc) (a : aid) γc_a size_a ev_init : vProp :=
  ∃ ty, ⌜ size_a = ty.(ty_size) ⌝ ∗
    Exchanges rcu_xchgN γtok γptrs l a γc_a ∗
    ResourceCInv rcu_ptrN l a γc_a ty ∗
    dvcinv_seen_acq γc_a {[ev_init]}.

(* Invariant on the `ptrs` -- a mapping for all memory locations currently not freed *)
Definition AlivePtrsInfo γtok γinfo γptrs γgeh γav ptrs ehist gehist : vProp :=
  [∗ map] l ↦ a ∈ ptrs, ∃ size_a γc_a Vi_a E_a ev_init,
      ⎡ a ↪[γinfo]□ (l, size_a, γc_a, Vi_a) ⎤ ∗
      (* Permission for freeing the pointer with this length.
      This is used for proving [RcuDomain_register]. *)
      ⎡ †l…size_a ⎤ ∗

      (* `E_a`: all inv accesses to the protected resources *)
      dvcinv_acc_auth γc_a ({[ev_init]} ∪ E_a) ∗

      (* Observation of every inv access is recorded as events in epoch history *)
      ([∗ set] ev ∈ E_a,
        epoch_event_info γgeh ev (dvcinv_seen_acq γc_a {[ev]})) ∗

      @{Vi_a} AllPtrsSeenInit γtok γptrs l a γc_a size_a ev_init ∗

      (* If this node is retired at epoch `e`, then
         accesses should be made in at most epoch `e+1` *)
        (* Case 1: this node is not retired *)
      ( ⌜ a ∉ fold_hist ehist ⌝
      ∨ (* Case 2: this node is retired at epoch `e` *)
        (∃ e Ie Vb,
          (* Observation of initial view is transferred by retirer *)
          ⎡ a ↪[γav]□ Vb ⎤ ∗
          ⌜ Vi_a ⊑ Vb ∧ ehist !! e = Some Ie ∧ a ∈ Ie ∧ E_a ⊆ fold_hist (take (e + 2) gehist) ⌝)).

(* Resources needed to perform operations (read/write) on slots, retired list, and global epoch *)
Definition SeenRcuInit γsb γrl γge lBag rList : vProp :=
  (* Needed to access the slotbag *)
  sbs.(IsSlotBag) γsb lBag ∗
  (* Needed to access the retired list *)
  rls.(IsRetiredList) γrl rList ∗
  (* Needed to access the global epoch location *)
  OmoEview γge {[0]}.

(* Collection of `epoch_event_info` for each mapping in `MaV` *)
Definition AllRetireEvents γeh γav MaV : vProp :=
  [∗ map] a↦Vb ∈ MaV,
    ⎡ a ↪[γav]□ Vb ⎤ ∗
    epoch_event_info γeh a (⊒Vb)%I.

(* Main invariant of RCU base specification *)
Definition RcuDomainInternal γd (d : loc) (Vbrcu : view) : vProp :=
  ∃ γsb γrl γtok γinfo γptrs γeh γgeh γrs γU γV γR γe_nums γfen γge γges γav (lBag rList : loc)
      info ptrs sbvmap slist rL ehist gehist MaV Hfen Eg omog mog Vbg,
    ⌜ γd = encode (γsb, γrl, γtok, γinfo, γptrs, γeh, γgeh, γrs,
                    γU, γV, γR, γe_nums, γfen, γge, γges, γav, d, lBag, rList) ⌝ ∗

    let R := fold_hist ehist in
    let ge := length ehist - 1 in (* Latest global epoch *)

    ⎡ ghost_map_auth γinfo (1/2) info ⎤ ∗
    ⎡ coP_ghost_map_auth γptrs 1 ptrs ⎤ ∗
    (* Epoch history for retire events *)
    epoch_history_auth γeh ehist ∗
    (* Epoch history for guard access events *)
    epoch_history_auth γgeh gehist ∗ ⌜ length gehist = length ehist ⌝ ∗
    ⎡ ghost_var γrs (1/2) R ⎤ ∗
    ⎡ ghost_map_auth γav 1 MaV ⎤ ∗ ⌜ dom MaV = R ⌝ ∗
    AllRetireEvents γeh γav MaV ∗

    (* Resources for internal data structure *)
    sbs.(SlotBag) γsb lBag sbvmap slist ∗
    rls.(RetiredList) γrl rList rL ∗

    (* Global fence history *)
    ScHist γfen γsb γge γges lBag Hfen ∗

    GhostEpochInformations γsb γV γeh γgeh γe_nums lBag ge slist sbvmap ∗
    SlotInfos γV γtok γeh γe_nums γfen slist sbvmap ge ∗
    UnlinkFlags γU info ehist ∗
    ⌜ R ⊆ (dom info) ⌝ ∗

    (* Resources and invariants on global epoch *)
    ⌜ 3 ≤ ge ∧ ge = (length omog + 2)%nat ⌝ ∗
    OmoAuth γge γges (1/2)%Qp Eg omog mog loc_interpretable ∗
    @{Vbg} append_only_loc (d >> domGEpoch) γge ∅ cas_only ∗
    GlobalEpochMsgInv γsb γge γeh γgeh γfen lBag (omo_write_op omog) ∗

    (* NA points-to resources for trivial locations *)
    @{Vbrcu} (∃ q, (d >> domLBag) ↦{q} #lBag) ∗
    @{Vbrcu} (∃ q, (d >> domRSet) ↦{q} #rList) ∗
    @{Vbrcu} SeenRcuInit γsb γrl γge lBag rList ∗

    AlivePtrsInfo γtok γinfo γptrs γgeh γav ptrs ehist gehist ∗
    ReclaimInfo γR γtok γeh info ge ∗

    ([∗ list] '(r,len,epoch) ∈ rL, ∃ a unlinked_e,
      Retired γinfo γptrs γU γR r len a ∗
      epoch_history_snap γeh epoch unlinked_e ∗
      ⌜ a ∈ unlinked_e ⌝) ∗

    (* if a created id is not finalized, then its ptr is live with that id *)
    ⌜ ∀ a l,
      a ∉ fold_hist (take (ge - 2) ehist) →
      (∃ info_a, info !! a = Some info_a ∧ info_a.1.1.1 = l) →
      ptrs !! l = Some a ⌝
  .

(* Definition of `RcuDomain` in the base specification (`gpfsl-examples/smr/rcu/base_spec.v`) *)
Definition RcuDomain γd (d : loc) : vProp :=
  ∃ (Vbrcu : view), ⊒Vbrcu ∗ inv rcu_invN (RcuDomainInternal γd d Vbrcu).

(* Observation of global epoch messages by guard operation (guard_activate) *)
Definition SeenEpochByGuardOp γge γges (vs : list (option nat * view)) : vProp :=
  ∃ omog gev geidx,
    OmoSnapOmo γge γges omog ∗
    OmoEview γge {[gev]} ∗ (* Observed a memory operation event `gev` on the global epoch field *)
    ⌜ (* `gev` is at the index `geidx` *)
      (* Note that this implies that `gev` corresponds to global epoch value `gen_of geidx + 3`
         when combined with `GlobalEpochMsgInv` in the main invariant *)
      lookup_omo omog geidx = Some gev
    ∧ (* This global epoch value is equal to or later than all previous epochs at which this guard was activated *)
      Forall (λ x, match x with | Some e => e ≤ gen_of geidx + 3 | None => True end) vs.*1 ⌝.

(* Observation of last release view of the slot *)
Definition SeenLastReleaseView (vs : list (option nat * view)) : vProp :=
  ∃ V, ⊒V ∗ ⌜ last vs.*2 = Some V ⌝.

(* Definition of `BaseInactive` in the base specification (`gpfsl-examples/smr/rcu/base_spec.v`) *)
Definition BaseInactive γd (g : loc) : vProp :=
  ∃ γsb γrl γtok γinfo γptrs γeh γgeh γrs γU γV γR γe_nums γfen γge γges γav (d lBag rList : loc)
      (slot : loc) (si : nat) vs,
    ⌜ γd = encode (γsb, γrl, γtok, γinfo, γptrs, γeh, γgeh, γrs,
                    γU, γV, γR, γe_nums, γfen, γge, γges, γav, d, lBag, rList) ⌝ ∗
    RcuDomain γd d ∗
    (* Points-to predicates for internal fields of the guard *)
    (g >> guardSlot) ↦ #slot ∗
    (g >> guardDom) ↦ #d ∗
    (* Permission to free this guard's internal fields *)
    ⎡ †g…guardSize ⎤ ∗
    (* Single-writer permission to write values to the slot for this guard *)
    sbs.(Slot) γsb lBag slot si vs ∗
    (* It is written in the slot that this guard is currently inactive *)
    ⌜ last vs.*1 = Some None ⌝ ∗
    (* Knowledge on what the owner of this guard has observed *)
    SeenEpochByGuardOp γge γges vs ∗ SeenLastReleaseView vs ∗
    (* Ghost resource which signals that this guard is inactive at all epochs *)
    ⎡ (⊤,{[sid si]}) ↦P2[γV]{ 1/2/2 } false ⎤.

(* Knowledge from the RAW synchronization during `guard_activate` *)
Definition GuardActivateSuccess γfen si (vs : list (option nat * view)) (e : nat) : vProp :=
  ∃ fidx hfen,
    (* Current thread has executed `fidx`th SC fence during `guard_activate` *)
    ⎡ mono_list_idx_own γfen fidx hfen ⎤ ∗
    ⌜ (* Such SC fence was earlier than the other thread executing `try_advance`
         who increases the global epoch to `e+1` or newer *)
      hfen.(ge_no) ≤ e
      (* Guard released an observation of slot_set *)
    ∧ hfen.(slot_obs) !! si = Some vs ⌝.

(* Resources necessary to access physical resources of
   a memory location with alloation ID `a` when `a` is protected by the guard *)
Definition Protected γtok γinfo γptrs (si : nat) (a : aid) (l : loc) : vProp :=
  ∃ γc_a size_a Vi_a,
    ⎡ a ↪[γinfo]□ (l, size_a, γc_a, Vi_a) ⎤ ∗
    (* The latest allocation ID of a memory location `l` is `a` *)
    ⎡ l ↪c[γptrs]{{[ssid si]}} a ⎤ ∗
    (* Token needed to access the view-dependent cancellable invariant containing the physical resource of `a` *)
    dvcinv_tok γc_a {[ssid si]} ∗
    (* Exchanges mechanism *)
    Exchanges rcu_xchgN γtok γptrs l a γc_a.

(* Definition of `BaseGuard` in the base specification (`gpfsl-examples/smr/rcu/base_spec.v`) *)
Definition BaseGuard γd γg (g : loc) (rV : gset aid) (G : gmap loc aid) : vProp :=
  ∃ γsb γrl γtok γinfo γptrs γeh γgeh γrs γU γV γR γe_nums γfen γge γges γav (d lBag rList : loc)
      (slot : loc) (si : nat) vs e ehistF gehistF,
    ⌜ γd = encode (γsb, γrl, γtok, γinfo, γptrs, γeh, γgeh, γrs,
                    γU, γV, γR, γe_nums, γfen, γge, γges, γav, d, lBag, rList) ⌝ ∗
    RcuDomain γd d ∗
    (* Points-to predicates for internal fields of the guard *)
    (g >> guardSlot) ↦ #slot ∗
    (g >> guardDom) ↦ #d ∗
    (* Permission to free this guard's internal fields *)
    ⎡ †g…guardSize ⎤ ∗
    (* Single-writer permission to write values to the slot for this guard *)
    sbs.(Slot) γsb lBag slot si vs ∗
    (* Knowledge on what the owner of this guard has observed *)
    SeenEpochByGuardOp γge γges vs ∗ SeenLastReleaseView vs ∗
    (* Knowledge from the RAW synchronization with SC fence during `guard_activate` *)
    GuardActivateSuccess γfen si vs e ∗

    (* This guard is currently activated at the epoch `e` *)
    ⌜ last vs.*1 = Some (Some e) ⌝ ∗
    ⎡ mono_nats_auth γe_nums {[sid si]} (1/2/2) e ⎤ ∗
    ⎡ (sid e,sid si) ↦p2[γV]{ 1/2/2 } true ⎤ ∗
    ⎡ (⊤∖{[sid e]},{[sid si]}) ↦P2[γV]{ 1/2/2 } false ⎤ ∗

    (* Permission to add a new event in epoch history
       and observation of events pushed by this guard *)
    epoch_history_guard γeh e si ∗
    epoch_history_guard γgeh e si ∗

    (* Observation of finalized events *)
    epoch_history_finalized γeh ehistF ∗ ⌜ rV = fold_hist ehistF ⌝ ∗
    epoch_history_finalized γgeh gehistF ∗
    ⌜ e = (length ehistF + 1)%nat ∧ length gehistF = length ehistF ⌝ ∗

    (* Observation of retire views of allocation IDs that were retired in the finalized epochs *)
    ([∗ set] a ∈ rV, ∃ Vb, ⊒Vb ∗ ⎡ a ↪[γav]□ Vb ⎤) ∗

    (* Some tokens needed to produce `Protected` resource below *)
    ⎡ ghost_map_auth γg 1 G ⎤ ∗ ⌜ (range G) ## rV ⌝ ∗
    ⎡ toks γtok ((⊤ ∖ (gset_to_coPset rV)) ∖ (gset_to_coPset (range G))) {[sid si]} ⎤ ∗

    (* Permissions to access the physical resources of all memory locations protected by the guard *)
    [∗ map] p ↦ i_p ∈ G,
        ⎡ p ↪[γg]□ i_p ⎤ ∗
        Protected γtok γinfo γptrs si i_p p
    .

(* Definition of `SeenRetired` in the base specification (`gpfsl-examples/smr/rcu/base_spec.v`) *)
Definition SeenRetired γd (a : aid) : vProp :=
  ∃ γsb γrl γtok γinfo γptrs γeh γgeh γrs γU γV γR γe_nums γfen γge γges γav (d lBag rList : loc) Vb,
    ⌜ γd = encode (γsb, γrl, γtok, γinfo, γptrs, γeh, γgeh, γrs,
                    γU, γV, γR, γe_nums, γfen, γge, γges, γav, d, lBag, rList) ⌝ ∗
    (* Observation of the retire view *)
    ⊒Vb ∗ ⎡ a ↪[γav]□ Vb ⎤.

(* Definition of `RetiredInfo` in the base specification (`gpfsl-examples/smr/rcu/base_spec.v`) *)
Definition RetiredInfo γd (a : aid) (P : vProp) : vProp :=
  ∃ γsb γrl γtok γinfo γptrs γeh γgeh γrs γU γV γR γe_nums γfen γge γges γav (d lBag rList : loc) Vb,
    ⌜ γd = encode (γsb, γrl, γtok, γinfo, γptrs, γeh, γgeh, γrs,
                    γU, γV, γR, γe_nums, γfen, γge, γges, γav, d, lBag, rList) ⌝ ∗
    @{Vb} P ∗ ⎡ a ↪[γav]□ Vb ⎤.

(* Proofs of some properties of Iris resources (Persistency, Objectiveness, Timelessness) *)
Global Instance ghost_epoch_informations_timeless γsb γV γeh γgeh γe_nums lBag ge slist sbvmap :
  Timeless (GhostEpochInformations γsb γV γeh γgeh γe_nums lBag ge slist sbvmap).
Proof.
  repeat (
    intros ||
    apply bi.sep_timeless || apply bi.exist_timeless ||
    apply big_sepM_timeless || apply big_sepL_timeless ||
    apply _ || case_match
  ).
Qed.
Global Instance ghost_epoch_informations_objective γsb γV γeh γgeh γe_nums lBag ge slist sbvmap :
  Objective (GhostEpochInformations γsb γV γeh γgeh γe_nums lBag ge slist sbvmap).
Proof.
  repeat (
    intros ||
    apply sep_objective || apply exists_objective ||
    apply big_sepM_objective || apply big_sepL_objective ||
    apply _ || case_match
  ).
Qed.
Global Instance slot_infos_timeless γV γtok γeh γe_nums γfen slist sbvmap ge :
  Timeless (SlotInfos γV γtok γeh γe_nums γfen slist sbvmap ge).
Proof.
  repeat (
    intros ||
    apply bi.sep_timeless || apply bi.exist_timeless ||
    apply big_sepM_timeless || apply big_sepL_timeless ||
    apply _ || case_match
  ).
Qed.
Global Instance RetirePerm_objective γd a : Objective (RetirePerm γd a) := _.
Global Instance RetirePerm_timeless γd a : Timeless (RetirePerm γd a) := _.
Global Instance BlockInfo_persistent γd l a ty : Persistent (BlockInfo γd l a ty).
Proof. apply _. Qed.
Global Instance BaseGuardedBlockInfo_persistent γd γg l a ty : Persistent (BaseGuardedBlockInfo γd γg l a ty).
Proof. apply _. Qed.
Global Instance RcuAuth_timeless γd R : Timeless (RcuAuth γd R).
Proof. apply _. Qed.
Global Instance RcuAuth_objective γd R : Objective (RcuAuth γd R).
Proof. apply _. Qed.
Global Instance RcuDomain_Persistent γd d : Persistent (RcuDomain γd d).
Proof. repeat (apply bi.exist_persistent; intros). apply _. Qed.
Global Instance RCUDomain_Objective γd d Vbrcu : Objective (RcuDomainInternal γd d Vbrcu).
Proof.
  repeat (
    intros ||
    apply sep_objective || apply exists_objective ||
    apply big_sepM_objective || apply big_sepL_objective || apply big_sepL2_objective ||
    apply _ || case_match
  ).
Qed.
Global Instance SeenRetired_persistent γd e : Persistent (SeenRetired γd e).
Proof. repeat (apply bi.exist_persistent; intros). apply _. Qed.
Global Instance RetiredInfo_persistent γd e P : Persistent P → Persistent (RetiredInfo γd e P).
Proof. intros. repeat (apply bi.exist_persistent; intros). apply _. Qed.
Global Instance RetiredInfo_objective γd e P : Objective (RetiredInfo γd e P).
Proof. repeat (apply exists_objective; intros). apply _. Qed.
Global Instance RetiredInfo_timeless γd a P : Timeless P → Timeless (RetiredInfo γd a P).
Proof. intros. repeat (apply bi.exist_timeless; intros). apply _. Qed.

(* Helper lemmas shared across all RCU proofs *)

Lemma last_lookup' `{A : Type} (l : list A) :
  last l = l !! (length l - 1).
Proof. rewrite last_lookup. replace (Init.Nat.pred (length l)) with (length l - 1) by lia. done. Qed.

Lemma top_diff_twice (E1 E2 : coPset) :
  ⊤ ∖ E1 ∖ (⊤ ∖ E2) = E2 ∖ E1.
Proof.
  rewrite difference_difference_l_L.
  rewrite (_: E1 ∪ (⊤ ∖ E2) = (⊤ ∖ E2) ∪ E1); [|set_solver-].
  rewrite -difference_difference_l_L.
  rewrite (_: ⊤ ∖ (⊤ ∖ E2) = E2); [done|].
  unfold_leibniz. apply set_equiv. intros. split.
  - intros.
    have H1 : x ∉ ⊤ ∖ E2 by set_solver +H.
    have H2 : x ∈ (⊤ : coPset) by set_solver-.
    set_solver +H1 H2.
  - intros.
    have H1 : x ∉ ⊤ ∖ E2 by set_solver +H.
    set_solver +H1.
Qed.

Lemma diff_join_again (E1 E2 : coPset) :
  E2 ⊆ E1 →
  (E1 ∖ E2) ∪ E2 = E1.
Proof.
  intros Sub. unfold_leibniz. apply set_equiv. intros x. split.
  - intros xIN. destruct (decide (x ∈ E2)) as [xE2|xE2]; set_solver +xIN Sub xE2.
  - intros xIN. destruct (decide (x ∈ E2)) as [xE2|xE2]; set_solver +xIN Sub xE2.
Qed.

Lemma top_diff_join_again (E : coPset) :
  (⊤ ∖ E) ∪ E = ⊤.
Proof. apply diff_join_again. set_solver-. Qed.

Lemma top_diff_singleton_join_singleton (x : positive) :
  (⊤ : coPset) ∖ {[x]} ∪ {[x]} = ⊤.
Proof. apply top_diff_join_again. Qed.

(* A variant of `epoch_history_finalized_prefix` lemma (in `gpfsl-examples/smr/logic/epoch_history.v`)
   which allows us to apply it even when `epoch_history_finalized` is under a view-at modality. *)
Lemma epoch_history_finalized_prefix_obj γ ehist ehistF V :
  epoch_history_auth γ ehist -∗
  @{V} epoch_history_finalized γ ehistF -∗
  ⌜ ehistF `prefix_of` (take (length ehist - 2) ehist) ⌝.
Proof.
  iIntros "Auth Fin".
  iDestruct (view_at_objective_iff _ V with "Auth") as "Auth".
  iCombine "Auth Fin" as "Res".
  iApply (view_at_objective_iff _ V).
  iApply (view_at_mono with "Res"); [done|].
  iIntros "[Auth Fin]".
  iApply (epoch_history_finalized_prefix with "Auth Fin").
  Unshelve. apply _.
Qed.

(* A variant of `epoch_history_finalized_prefix` lemma (in `gpfsl-examples/smr/logic/epoch_history.v`)
   which allows us to apply it even when `epoch_history_finalized` is under a view-at modality. *)
Lemma epoch_history_finalized_prefix_obj' γ ehist ehistF :
  epoch_history_auth γ ehist -∗
  (∃ V, @{V} epoch_history_finalized γ ehistF) -∗
  ⌜ ehistF `prefix_of` (take (length ehist - 2) ehist) ⌝.
Proof.
  iIntros "Auth [%V Fin]".
  iApply (epoch_history_finalized_prefix_obj with "Auth Fin").
Qed.

(* A variant of `epoch_history_finalized_valid` lemma (in `gpfsl-examples/smr/logic/epoch_history.v`)
   which allows us to apply it even when `epoch_history_finalized` is under a view-at modality. *)
Lemma epoch_history_finalized_valid_obj_2 γ ehistF ehistF' V V' :
  @{V} epoch_history_finalized γ ehistF -∗
  @{V'} epoch_history_finalized γ ehistF' -∗
  ⌜ ehistF `prefix_of` ehistF' ∨ ehistF' `prefix_of` ehistF ⌝.
Proof.
  iIntros "F F'".
  iDestruct (view_at_mono_2 _ (V ⊔ V') with "F") as "F"; [solve_lat|].
  iDestruct (view_at_mono_2 _ (V ⊔ V') with "F'") as "F'"; [solve_lat|].
  iCombine "F F'" as "F".
  iApply (view_at_objective_iff _ (V ⊔ V')). iApply (view_at_mono with "F"); [done|].
  iIntros "[F F']".
  iApply (epoch_history_finalized_valid with "F F'").
  Unshelve. apply _.
Qed.

(* A variant of `epoch_history_finalized_valid` lemma (in `gpfsl-examples/smr/logic/epoch_history.v`)
   which allows us to apply it even when `epoch_history_finalized` is under a view-at modality. *)
Lemma epoch_history_finalized_valid_obj_1 γ ehistF ehistF' V :
  @{V} epoch_history_finalized γ ehistF -∗
  epoch_history_finalized γ ehistF' -∗
  ⌜ ehistF `prefix_of` ehistF' ∨ ehistF' `prefix_of` ehistF ⌝.
Proof.
  iIntros "F F'".
  iDestruct (view_at_intro with "F'") as (V') "[_ F']".
  iApply (epoch_history_finalized_valid_obj_2 with "F F'").
Qed.

(* A variant of `epoch_history_finalized_snap` lemma (in `gpfsl-examples/smr/logic/epoch_history.v`)
   which allows us to apply it even when `epoch_history_finalized` is under a view-at modality. *)
Lemma epoch_history_finalized_snap_obj γ e ehistF Ie V :
  e < length ehistF →
  @{V} epoch_history_finalized γ ehistF -∗
  epoch_history_snap γ e Ie -∗
  ⌜ ∃ Ie', ehistF !! e = Some Ie' ∧ Ie ⊆ Ie' ⌝.
Proof.
  iIntros (LTe) "Fin Snap".
  iDestruct (view_at_objective_iff _ V with "Snap") as "Snap".
  iCombine "Fin Snap" as "Res".
  iApply (view_at_objective_iff _ V).
  iApply (view_at_mono with "Res"); [done|].
  iIntros "[Fin Snap]".
  iApply (epoch_history_finalized_snap with "Fin Snap"). done.
  Unshelve. apply _.
Qed.

(* A variant of `epoch_history_finalized_snap` lemma (in `gpfsl-examples/smr/logic/epoch_history.v`)
   which allows us to apply it even when `epoch_history_finalized` is under a view-at modality. *)
Lemma epoch_history_finalized_snap_obj' γ e ehistF Ie :
  e < length ehistF →
  (∃ V, @{V} epoch_history_finalized γ ehistF) -∗
  epoch_history_snap γ e Ie -∗
  ⌜ ∃ Ie', ehistF !! e = Some Ie' ∧ Ie ⊆ Ie' ⌝.
Proof.
  iIntros (LTe) "[%V Fin] Snap".
  iApply (epoch_history_finalized_snap_obj with "Fin Snap"). done.
Qed.

(* Weakening lemma of `mono_nats_lb` resources *)
Lemma mono_nats_lb_subseteq γ E1 E2 n :
  E2 ⊆ E1 → mono_nats_lb γ E1 n -∗ mono_nats_lb γ E2 n.
Proof.
  iIntros (Sub) "H".
  rewrite -(diff_join_again E1 E2); [|done].
  rewrite mono_nats_lb_union; [|set_solver-].
  iDestruct "H" as "[_ H]". iFrame "H".
Qed.

(* Put `R` into big_sepL so that we can use `big_sepL_impl` to prove another big_sepL goal *)
Lemma into_big_sepL `{A : Type} (l : list A) (idx : nat) (R : vProp) :
  R -∗
  (if decide (idx < length l) then emp else R) ∗
  [∗ list] i↦_ ∈ l,
    if decide (i = idx)
    then R
    else emp.
Proof.
  iIntros "R". iInduction l as [|x l] "IH" using rev_ind.
  { simpl. iFrame. }

  iDestruct ("IH" with "R") as "[Res BIG]". iClear "IH".
  rewrite big_sepL_snoc app_length /=. iFrame "BIG".
  destruct (decide (idx < length l)) as [LT|nLT].
  - rewrite (@decide_True _ (idx < length l + 1)); [|lia].
    rewrite (@decide_False _ (length l = idx)); [|lia]. done.
  - destruct (decide (idx = length l)) as [->|NEQ].
    + rewrite !decide_True; [|lia..]. iFrame.
    + rewrite !decide_False; [|lia..]. iFrame.
Qed.

(* Special case of `big_sepL2_snoc` rule from Iris standard library
   designed to be applied to `SlotMsgInv` *)
Lemma big_sepL2_adj_snoc `{A : Type} (l : list A) (Φ : nat → A → A → vProp) xf x :
  last l = Some xf →
  ([∗ list] i↦x1;x2 ∈ take (length (l ++ [x]) - 1) (l ++ [x]); drop 1 (l ++ [x]), Φ i x1 x2) ⊣⊢
  ([∗ list] i↦x1;x2 ∈ take (length l - 1) l; drop 1 l, Φ i x1 x2) ∗ Φ (length l - 1) xf x.
Proof.
  intros LASTl.
  have Nl : l ≠ [] by destruct l.
  have NZl : length l ≠ 0 by destruct l; try done; simpl; lia.

  rewrite app_length /= Nat.add_sub. rewrite take_app_ge; [|done].
  rewrite (_: length l - length l = 0); [|lia]. rewrite take_0. simplify_list_eq.
  rewrite -{1}(take_drop (length l - 1) l) (_: drop (length l - 1) l = [xf]); last first.
  { rewrite last_lookup' in LASTl. erewrite drop_S; [|done]. rewrite drop_ge; [|lia]. done. }
  rewrite drop_app_le; [|lia]. rewrite big_sepL2_snoc.
  rewrite take_length Nat.min_l; [|lia]. done.
Qed.

(* A variant of `big_sepL_impl` lemma from Iris standard library
   which now allows us to put an additional resource `Res` when proving `Φ k x -∗ Φ' k x` *)
Lemma big_sepL_impl_res `{A : Type} (l : list A) (Res : vProp) (Φ Φ' : nat → A → vProp) :
  Res -∗
  ([∗ list] k↦x ∈ l, Φ k x) -∗
  □ (∀ k x, ⌜ l !! k = Some x ⌝ -∗ Res -∗ Φ k x -∗ Res ∗ Φ' k x) -∗
  Res ∗ [∗ list] k↦x ∈ l, Φ' k x.
Proof.
  iIntros "Res BIG #UPD".
  iInduction l as [|x l] "IH" using rev_ind.
  { iFrame "Res". simpl. done. }

  iDestruct (big_sepL_snoc with "BIG") as "[BIG H]".
  iDestruct ("IH" with "[] Res BIG") as "[Res BIG]".
  { iModIntro. iIntros (k y Hk). iApply "UPD".
    iPureIntro. rewrite lookup_app_l; [done|].
    apply lookup_lt_Some in Hk. done. }

  iClear "IH".
  iDestruct ("UPD" with "[] Res H") as "[Res H]".
  { iPureIntro. rewrite lookup_app_1_eq. done. }
  iFrame "Res". iApply big_sepL_snoc. iFrame.
Qed.

(* A variant of `big_sepL_bupd` lemma from Iris standard library
   which now allows us to put an additional resource `Res` when proving `Φ k x ==∗ Φ' k x` *)
Lemma big_sepL_bupd_res `{A : Type} (l : list A) (Res : vProp) (Φ Φ' : nat → A → vProp) :
  Res -∗
  ([∗ list] k↦x ∈ l, Φ k x) -∗
  □ (∀ k x, ⌜ l !! k = Some x ⌝ -∗ Res -∗ Φ k x ==∗ Res ∗ Φ' k x)
  ==∗
  Res ∗ [∗ list] k↦x ∈ l, Φ' k x.
Proof.
  iIntros "Res BIG #UPD".
  iInduction l as [|x l] "IH" using rev_ind.
  { iModIntro. iFrame "Res". simpl. done. }

  iDestruct (big_sepL_snoc with "BIG") as "[BIG H]".
  iMod ("IH" with "[] Res BIG") as "[Res BIG]".
  { iModIntro. iIntros (k y Hk). iApply "UPD".
    iPureIntro. rewrite lookup_app_l; [done|].
    apply lookup_lt_Some in Hk. done. }

  iClear "IH".
  iMod ("UPD" with "[] Res H") as "[Res H]".
  { iPureIntro. rewrite lookup_app_1_eq. done. }
  iModIntro. iFrame "Res". iApply big_sepL_snoc. iFrame.
Qed.

(* A variant of `big_sepM_impl` lemma from Iris standard library
   which now allows us to put an additional resource `Res` when proving `Φ k x -∗ Φ' k x` *)
Lemma big_sepM_impl_res {K V : Type} `{Countable K} (m : gmap K V) (Res : vProp) (Φ Φ' : K → V → vProp) :
  Res -∗
  ([∗ map] k↦x ∈ m, Φ k x) -∗
  □ (∀ k x, ⌜ m !! k = Some x ⌝ -∗ Res -∗ Φ k x -∗ Res ∗ Φ' k x) -∗
  Res ∗ [∗ map] k↦x ∈ m, Φ' k x.
Proof.
  iIntros "Res BIG #UPD".
  iInduction m as [|k x m] "IH" using map_ind.
  { iFrame "Res". simpl. done. }

  iDestruct (big_sepM_insert with "BIG") as "[H BIG]"; [done|].
  iDestruct ("IH" with "[] Res BIG") as "[Res BIG]".
  { iModIntro. iIntros (k' x' Hk'). iApply "UPD".
    iPureIntro. rewrite lookup_insert_ne; [done|].
    unfold not. intros. subst k'. rewrite H0 in Hk'. done. }

  iClear "IH".
  iDestruct ("UPD" with "[] Res H") as "[Res H]".
  { iPureIntro. rewrite lookup_insert. done. }
  iFrame "Res". iApply big_sepM_insert; [done|]. iFrame.
Qed.

(* Each guard's epoch `e` can only be at least `ge-1` where `ge` is the current global epoch *)
Lemma slot_infos_mono_nats_auth_lb γV γtok γeh γe_nums γfen slist sbvmap ge si q e :
  SlotInfos γV γtok γeh γe_nums γfen slist sbvmap ge -∗
  ⎡ mono_nats_auth γe_nums {[sid si]} q e ⎤ -∗
  ⌜ ge-1 ≤ e ⌝.
Proof.
  iIntros "SI si=e".
  iDestruct "SI" as (?) "(_ & lb & _)".
  iDestruct (mono_nats_auth_lb_valid with "si=e lb") as "%Le"; [set_solver-|].
  iPureIntro. done.
Qed.

Lemma SlotInfosInner_update_unaffected γV γtok γeh γe_nums γfen sbvmap ge reclaimable si slot slot' vs' :
  slot ≠ slot' →
  SlotInfosInner γV γtok γeh γe_nums γfen sbvmap ge reclaimable si slot -∗
  SlotInfosInner γV γtok γeh γe_nums γfen (<[slot':=vs']> sbvmap) ge reclaimable si slot.
Proof.
  iIntros (NEQslot) "Inner".
  iDestruct "Inner" as (???) "((%sbvmap2slot & %Ng_vs & %INCview & %INCepoch & %Lege) &
    SMI & si↦γV & si↦γV' & CASE_Aflag)".
  iExists vs,ep,Aflag. iFrame "SMI si↦γV si↦γV' CASE_Aflag".
  iPureIntro. split_and!; try done. rewrite lookup_insert_ne; done.
Qed.

Lemma GE_minus_inner_update_unaffected γsb γV γeh γgeh γe_nums lBag e sbvmap si slot slot' vs' :
  slot ≠ slot' →
  GE_minus_inner γsb γV γeh γgeh γe_nums lBag e sbvmap si slot -∗
  GE_minus_inner γsb γV γeh γgeh γe_nums lBag e (<[slot':=vs']> sbvmap) si slot.
Proof.
  iIntros (NEQslot) "Inner". iDestruct "Inner" as (?) "[si↦γV CASE_Aflag]".
  destruct Aflag.
  - iDestruct "CASE_Aflag" as (?) "[[%H1 %H2] H]".
    iExists _. iFrame "si↦γV". iExists vs. iFrame.
    iPureIntro. split; [|done]. rewrite lookup_insert_ne; done.
  - iExists _. iFrame "si↦γV". done.
Qed.

(* The epoch number `hfen.(ge_no)` in every fence resource lies between 3 and `ge`
   where `ge` is the current global epoch number *)
Lemma fence_epoch_bound γsb γfen γge γges Hfen fidx hfen q q' Eg omog mog lBag (ge := length omog + 2) :
  ⎡ mono_list_idx_own γfen fidx hfen ⎤ -∗
  ⎡ mono_list_auth_own γfen q Hfen ⎤ -∗
  OmoAuth γge γges q' Eg omog mog loc_interpretable -∗
  HistFenceRes γsb γge γges lBag Hfen -∗
  ⌜ 3 ≤ hfen.(ge_no) ≤ ge ⌝.
Proof.
  iIntros "#IDXfidx Hγfen● Hγge● #HFR".
  iDestruct (mono_list_auth_idx_lookup with "Hγfen● IDXfidx") as %Hfenfidx.

  iDestruct (big_sepL_lookup with "HFR") as "H"; [exact Hfenfidx|].
  iDestruct "H" as "[%LE3 Obs]".
  iEval (rewrite /Seen -sc_sep) in "Obs". iDestruct "Obs" as "[H _]".
  iDestruct "H" as (omog' geidx gev) "H".
  iEval (rewrite -!sc_sep) in "H". iDestruct "H" as "(Hγge◯ & _ & %Pures)".
  destruct Pures as [Hgeidx EQgen].
  iEval (rewrite (objective_objectively (OmoSnapOmo γge γges omog'))) in "Hγge◯".
  iEval (rewrite sc_objectively_elim monPred_objectively_elim) in "Hγge◯".

  iDestruct (OmoAuth_OmoSnapOmo with "Hγge● Hγge◯") as %PRE.
  eapply lookup_omo_mono in Hgeidx as Hgeidx'; [|done].
  apply lookup_omo_lt_Some in Hgeidx' as LT.
  iPureIntro. lia.
Qed.

(* Convenience lemma that applies the monotonicity invariant `HistFenceMono`
   to the specific fence resources `hfen1` and `hfen2` *)
Lemma fence_history_monotone γfen q Hfen fidx1 fidx2 hfen1 hfen2 :
  fidx1 < fidx2 →
  ⎡ mono_list_idx_own γfen fidx1 hfen1 ⎤ -∗
  ⎡ mono_list_idx_own γfen fidx2 hfen2 ⎤ -∗
  ⎡ mono_list_auth_own γfen q Hfen ⎤ -∗
  HistFenceMono γfen Hfen -∗
  ⌜ hfen1.(ge_no) ≤ hfen2.(ge_no)
  ∧ (∀ si vs, hfen1.(slot_obs) !! si = Some vs →
      ∃ vs', hfen2.(slot_obs) !! si = Some vs' ∧ vs `prefix_of` vs') ⌝.
Proof.
  iIntros (LTfidx1fidx2) "#IDXfidx1 #IDXfidx2 Hγfen● HFMono".
  iDestruct (mono_list_auth_idx_lookup with "Hγfen● IDXfidx2") as %Hfenfidx2.
  iDestruct (big_sepL_lookup with "HFMono") as "H"; [exact Hfenfidx2|].
  iDestruct "H" as (?) "[Hγfen◯ [%LEfidx2Hfen' %COND]]".

  have [hfen Hfen'fidx1] : is_Some (Hfen' !! fidx1).
  { rewrite lookup_lt_is_Some. lia. }
  iDestruct (mono_list_idx_own_get with "Hγfen◯") as "IDX"; [exact Hfen'fidx1|].
  iDestruct (mono_list_idx_agree with "IDXfidx1 IDX") as %<-. iClear "IDX".

  eapply COND in Hfen'fidx1 as H; [|lia].
  iPureIntro. done.
Qed.

(* Direct consequence of `fence_history_monotone` lemma
   that says strict inequality between fence resources determines the order between fence indices *)
Lemma fence_is_lt γfen q Hfen fidx1 fidx2 hfen1 hfen2 :
  hfen1.(ge_no) < hfen2.(ge_no) →
  ⎡ mono_list_idx_own γfen fidx1 hfen1 ⎤ -∗
  ⎡ mono_list_idx_own γfen fidx2 hfen2 ⎤ -∗
  ⎡ mono_list_auth_own γfen q Hfen ⎤ -∗
  HistFenceMono γfen Hfen -∗
  ⌜ fidx1 < fidx2 ⌝.
Proof.
  iIntros (LTgen) "#IDXfidx1 #IDXfidx2 Hγfen● #HFMono".
  destruct (le_lt_dec fidx2 fidx1) as [LEfidx2fidx1|LTfidx1fidx2]; [|done].
  iExFalso.
  destruct (decide (fidx2 = fidx1)) as [->|NEQfidx2fidx1].
  { iDestruct (mono_list_idx_agree with "IDXfidx1 IDXfidx2") as %<-. lia. }

  iDestruct (fence_history_monotone with "IDXfidx2 IDXfidx1 Hγfen● HFMono") as %[? _]; lia.
Qed.

(* If `may_advance` succeeds on the current `slot` (with latest epoch),
   then we can get `mono_nats_lb` for the latest epoch *)
Lemma SlotInfosInner_mono_nats_lb_latest γV γtok γeh γe_nums γfen sbvmap ge reclaimable si slot Hfen fidx hfen :
  (* Success condition of `may_advance` *)
  hfen.(ge_no) = ge →
  (∀ vs vs', sbvmap !! slot = Some vs → hfen.(slot_obs) !! si = Some vs' →
    ∃ i, length vs' - 1 ≤ i ∧ (vs.*1 !! i = Some None ∨ vs.*1 !! i = Some (Some ge))) →
  SlotInfosInner γV γtok γeh γe_nums γfen sbvmap ge reclaimable si slot -∗
  ⎡ mono_list_idx_own γfen fidx hfen ⎤ -∗
  ⎡ mono_list_auth_own γfen 1 Hfen ⎤ -∗
  HistFenceMono γfen Hfen
  ==∗
  ⎡ mono_nats_lb γe_nums {[sid si]} ge ⎤ ∗
  SlotInfosInner γV γtok γeh γe_nums γfen sbvmap ge reclaimable si slot ∗
  ⎡ mono_list_auth_own γfen 1 Hfen ⎤.
Proof.
  iIntros (EQgenhfen SuccCond) "Inner #IDXfidx Hγfen● #HFMono".
  iDestruct "Inner" as (???) "((%sbvmapslot & %Nvs & %INCview & %INCepoch & %UBge) &
    Inner1 & Inner2 & Inner3 & CASE_Aflag)".

  destruct Aflag.
  - iDestruct "CASE_Aflag" as (ehistF fidx' hfen') "(eGf & Toks & Hγe_nums● & #IDXfidx' &
      (%LASTvs & -> & %hfen'si & %EQgenhfen'))".

    destruct (le_lt_dec ge hfen'.(ge_no)) as [LEge|LTge].
    { iDestruct (mono_nats_lb_get with "Hγe_nums●") as "#Hγe_nums◯".
      iDestruct (mono_nats_lb_le ge with "Hγe_nums◯") as "Hγe_nums◯'"; [lia|].
      iModIntro. iFrame "Hγe_nums◯' Hγfen●".
      repeat iExists _. iFrame. iSplitR; [done|].
      repeat iExists _. iFrame. iFrame "IDXfidx'". done. }

    iDestruct (fence_is_lt with "IDXfidx' IDXfidx Hγfen● HFMono") as %LTfidx'fidx; [lia|].
    iDestruct (fence_history_monotone with "IDXfidx' IDXfidx Hγfen● HFMono") as %[_ COND]; [done|].

    apply COND in hfen'si as H.
    destruct H as (vs' & hfensi & PREvsvs').
    apply prefix_length in PREvsvs' as LElenvsvs'.

    eapply SuccCond in sbvmapslot as H; [|exact hfensi].
    destruct H as (i & LEi & [Hi|Hi]); apply lookup_lt_Some in Hi as LTi;
    rewrite fmap_length in LTi; (have EQi : i = length vs - 1 by lia); subst i;
    rewrite list_lookup_fmap -last_lookup' -fmap_last LASTvs in Hi; inversion Hi. lia.
  - iDestruct "CASE_Aflag" as "[Tok (%ge' & %CONDge' & Hγe_nums● & _)]".
    iMod (mono_nats_auth_update ge with "Hγe_nums●") as "[Hγe_nums● #Hγe_nums◯]"; [lia|].

    iModIntro. iFrame "Hγe_nums◯ Hγfen●".
    repeat iExists _. iFrame. iSplitR; [done|]. iFrame. iSplitR; [iPureIntro; lia|].
    iRight. iLeft. repeat iExists _. iFrame "IDXfidx". iPureIntro. split; [done|].
    intros vs' Hvs'. apply SuccCond; done.
Qed.

(* Lemma for RAW synchronization in `may_advance`:
      If `guard_activate` at an old epoch has won the race in RAW synchronization (i.e., executed SC fence earlier)
   then `may_advance` will not increase the global epoch. *)
Lemma old_slot_set_blocks_may_advance e vs γsb γfen Hfen lBag sbvmap slist hfen1 hfen2 fidx1 fidx2 si q V slot :
  e ≤ hfen1.(ge_no) < hfen2.(ge_no) →
  (* Last slot message was released by SC fence *)
  hfen1.(slot_obs) !! si = Some (vs ++ [(Some e, V)]) →
  (* SC fence by `guard_activate` *)
  ⎡ mono_list_idx_own γfen fidx1 hfen1 ⎤ -∗
  (* SC fence of successful `may_advance` *)
  ⎡ mono_list_idx_own γfen fidx2 hfen2 ⎤ -∗
  HistFenceMono γfen Hfen -∗
  ⎡ mono_list_auth_own γfen q Hfen ⎤ -∗
  sbs.(SlotBag) γsb lBag sbvmap slist -∗
  sbs.(Slot) γsb lBag slot si (vs ++ [(Some e, V)]) -∗
  (* `may_advance` cannot be successful on the slot `si` if existed at that moment *)
  (∀ vs',
    ⌜ hfen2.(slot_obs) !! si = Some vs' ⌝ -∗
    ∃ vs'' i,
      (∃ slot' Vb, @{Vb} sbs.(SeenSlot) γsb lBag slot' si vs'') ∗
      ⌜ length vs' - 1 ≤ i
      ∧ (vs''.*1 !! i = Some None ∨ vs''.*1 !! i = Some (Some hfen2.(ge_no))) ⌝) -∗
  False.
Proof.
  iIntros (CONDLeLt hfen1si) "#IDXfidx1 #IDXfidx2 #HFMono Hγfen● Hγsb● Slot #COND_may_advance".
  iDestruct (fence_is_lt with "IDXfidx1 IDXfidx2 Hγfen● HFMono") as %LTfidx1fidx2; [lia|].

  (* Now derive contradiction by showing that may_advance cannot succeed due to our previous slot_set *)
  (* First use monotonicity to show that may_advance should observe our previous slot_set *)
  iAssert (⌜ ∃ vs', hfen2.(slot_obs) !! si = Some vs' ∧ (vs ++ [(Some e, V)]) `prefix_of` vs' ⌝)%I
    with "[-]" as %(vs' & hfen2si & PREvsvs').
  { iDestruct (fence_history_monotone with "IDXfidx1 IDXfidx2 Hγfen● HFMono") as %[_ COND]; [done|].
    apply COND in hfen1si as H. destruct H as (vs' & hfen2si & PRE).
    iPureIntro. eexists. done. }

  iDestruct ("COND_may_advance" $! vs' with "[]") as "H"; [done|].
  iDestruct "H" as (vs'' i) "[SeenSlot [%GEi %CASEvs'']]".
  have LTi : i < length vs''.
  { destruct CASEvs'' as [H|H]; apply lookup_lt_Some in H; rewrite fmap_length in H; done. }

  iAssert (⌜ vs'' = vs ++ [(Some e, V)] ⌝)%I with "[-]" as %->.
  { iDestruct "SeenSlot" as (??) "SeenSlot".

    (* FIXME: make `-obj` lemma for lemmas in slotbag spec *)
    iCombine "Hγsb● Slot" as "Res".
    iDestruct (view_at_intro with "Res") as (Vb') "[_ Res@Vb']".
    iDestruct (view_at_mono_2 _ (Vb ⊔ Vb') with "SeenSlot") as "SeenSlot@V"; [solve_lat|].
    iDestruct (view_at_mono_2 _ (Vb ⊔ Vb') with "Res@Vb'") as "Res@V"; [solve_lat|].
    iCombine "SeenSlot@V Res@V" as "Res".
    iApply (view_at_objective_iff _ (Vb ⊔ Vb')). iApply (view_at_mono with "Res"); [done|].
    iIntros "[#SeenSlot [Hγsb● Slot]]".
    iDestruct (sbs.(Slot_SeenSlot) with "Slot") as "#SeenSlot'".
    iDestruct (sbs.(SeenSlot_valid) with "SeenSlot SeenSlot'") as %[-> _].
    iDestruct (sbs.(SlotBag_lookup) with "Hγsb● Slot") as %[slistsi sbvmapslot].
    iDestruct (sbs.(SlotBag_SeenSlot) with "Hγsb● SeenSlot") as %[_ H].
    destruct H as (vs''' & sbvmapslot' & PRE).
    rewrite sbvmapslot in sbvmapslot'. inversion sbvmapslot'. subst vs'''. clear sbvmapslot'.

    iPureIntro. eapply prefix_length_eq; [done|].
    apply prefix_length in PREvsvs'. lia. }

  rewrite app_length /= in LTi. apply prefix_length in PREvsvs' as LE.
  rewrite app_length /= in LE.
  have EQi : i = length vs by lia. subst i.
  rewrite list_lookup_fmap lookup_app_1_eq /= in CASEvs''.
  destruct CASEvs'' as [H|H]; [done|].
  inversion H. lia.
  Unshelve. apply _.
Qed.

(* Specialized SC fence rule coupled with fence history *)
Lemma Fence_SC_hist gidx rel_slot γsb γfen γge γges lBag Hfen tid (E : coPset) :
  ↑histN ⊆ E →
  {{{ let hfen := mkHistFence gidx (match rel_slot with | Some (si, vs) => {[si := vs]} | None => ∅ end) in
      (* SC history assertion *)
      ScHist γfen γsb γge γges lBag Hfen ∗
      (* New observation to transfer to other threads *)
      Seen γsb γge γges lBag hfen }}}
    FenceSC @ tid; E
  {{{ hfen, RET #☠;
      let Hfen' := Hfen ++ [hfen] in
      ScHist γfen γsb γge γges lBag Hfen' ∗
      Seen γsb γge γges lBag hfen ∗
      ⌜ gidx ≤ hfen.(ge_no)
      ∧ match rel_slot with
        | Some (si, vs) =>
            ∃ vs', hfen.(slot_obs) !! si = Some vs' ∧ vs `prefix_of` vs'
        | None => True
        end ⌝ }}}.
Proof.
  iIntros (SubE Φ) "[(Hγfen● & #HFMono & #HFR) [(%omog & %geidx & %gev & #omog◯ &
    #⊒gev & [%Hgeidx %EQgidx]) #SeenSlot]] HΦ". simpl in EQgidx.
  wp_apply wp_fupd.

  iAssert (|==> <sc> OmoSnapOmo γge γges omog)%I with "[]" as ">#omog◯@sc".
  { iApply sc_objectively_intro. iApply objective_objectively. iFrame "omog◯". }

  iAssert (|==> <sc> emp)%I with "[]" as ">#emp@sc".
  { iApply sc_objectively_intro. done. }

  iAssert (|==> <sc> ⌜ lookup_omo omog geidx = Some gev ∧ gen_of geidx = gen_of geidx ⌝)%I
    with "[]" as ">#Pure@sc".
  { iApply sc_objectively_intro. done. }

  (* Case analysis: is there previous SC fence? *)
  destruct (decide (Hfen = [])) as [->|NEQhfen].
  - (* Case 1: This is first SC fence *)
    iMod sc_True_intro as "#True@sc".

    wp_apply (wp_sc_fence false false _
      (OmoEview γge {[gev]} ∗
        match rel_slot with
        | Some (si, vs) => ∃ slot, sbs.(SeenSlot) γsb lBag slot si vs
        | None => emp
        end)%I with "[$True@sc]"); [solve_ndisj|..].
    { iFrame "⊒gev". destruct rel_slot as [[si vs]|]; [|done].
      iEval (rewrite big_sepM_singleton) in "SeenSlot". iFrame "SeenSlot". }

    iIntros "[_ #Res@sc]".
    set hfen := mkHistFence (gen_of geidx + 3)
      (match rel_slot with | Some (si, vs) => {[si := vs]} | None => ∅ end).
    iMod (mono_list_auth_own_update [hfen] with "Hγfen●") as "[Hγfen● #Hγfen◯]"; [by apply prefix_nil|].
    iModIntro. iApply ("HΦ" $! hfen). iFrame "Hγfen●".
    iSplitL; first iSplitL; last iSplitL.
    + iApply big_sepL_singleton. iFrame "Hγfen◯". iPureIntro. split; [simpl; lia|].
      intros i hfen' Hi LT. lia.
    + iApply big_sepL_singleton. iSplitR; last iSplitL.
      * iPureIntro. subst hfen. simpl. lia.
      * iDestruct "Res@sc" as "[H _]".
        iExists omog,geidx,gev. rewrite -!sc_sep. iFrame "H omog◯@sc".
        subst hfen. simpl. rewrite Nat.add_sub. iFrame "Pure@sc".
      * subst hfen. simpl. destruct rel_slot as [[si vs]|].
        -- rewrite big_sepM_singleton.
           iEval (rewrite -sc_sep) in "Res@sc". iDestruct "Res@sc" as "[_ H]". iFrame "H".
        -- rewrite big_sepM_empty. iFrame "emp@sc".
    + iSplitL.
      * repeat iExists _. iFrame "#". iPureIntro. split; [done|]. subst hfen. simpl. lia.
      * subst hfen. simpl. destruct rel_slot as [[si vs]|].
        -- iFrame "SeenSlot".
        -- iApply big_sepM_empty. done.
    + iPureIntro. subst hfen. simpl. split; [lia|]. destruct rel_slot as [[si vs]|]; [|done].
      exists vs. split; [|done]. rewrite lookup_singleton. done.
  - (* Case 2: This is not the first SC fence *)
    have [hfenf LASTHfen] : is_Some (last Hfen) by rewrite last_is_Some.
    rewrite last_lookup' in LASTHfen.
    iDestruct (big_sepL_lookup with "HFR") as "H"; [exact LASTHfen|].
    iDestruct "H" as "[%Le3hfenf HFO@sc]".

    wp_apply (wp_sc_fence false false _
      (OmoEview γge {[gev]} ∗
        match rel_slot with
        | Some (si, vs) => ∃ slot, sbs.(SeenSlot) γsb lBag slot si vs
        | None => emp
        end)%I with "[$HFO@sc]"); [solve_ndisj|..].
    { iFrame "⊒gev". destruct rel_slot as [[si vs]|]; [|done].
      iEval (rewrite big_sepM_singleton) in "SeenSlot". iFrame "SeenSlot". }
    iIntros "[#HFO #Res@sc]".

    set hfen := mkHistFence (hfenf.(ge_no) `max` gidx)
      (match rel_slot with
       | Some (si, vs) =>
           let vs' := match hfenf.(slot_obs) !! si with
                      | Some vs'' =>
                          if decide (vs `prefix_of` vs'')
                          then vs''
                          else vs
                      | None => vs
                      end in
           <[si := vs']> hfenf.(slot_obs)
       | None => hfenf.(slot_obs)
       end).
    iMod (mono_list_auth_own_update (Hfen ++ [hfen]) with "Hγfen●") as "[Hγfen● #Hγfen◯]"; [by apply prefix_app_r|].
    iModIntro. iApply ("HΦ" $! hfen). iFrame "Hγfen●".
    iSplitL; first iSplitL; last iSplitL.
    + iApply big_sepL_snoc. iFrame "HFMono". iExists _. iFrame "Hγfen◯".
      rewrite app_length /=. iSplitR; [iPureIntro; lia|].
      iIntros (i hfen' Hi LTi). rewrite lookup_app_l in Hi; [|lia]. iSplitR.
      { destruct (decide (i = length Hfen - 1)) as [->|NEQi].
        - rewrite LASTHfen in Hi. inversion Hi. subst hfen'. clear Hi.
          iPureIntro. lia.
        - iAssert (⌜ hfen'.(ge_no) ≤ hfenf.(ge_no) ⌝)%I with "[-]" as %Le; [|iPureIntro; lia].
          iDestruct (big_sepL_lookup with "HFMono") as "H"; [exact LASTHfen|].
          iDestruct "H" as (?) "[Hγfen◯' [%Lelen %COND]]".

          iAssert (⌜ Hfen' !! i = Some hfen' ⌝)%I with "[-]" as %Hi'.
          { have [hfen'' Hi'] : is_Some (Hfen' !! i).
            { rewrite lookup_lt_is_Some. lia. }
            iDestruct (mono_list_idx_own_get i with "Hγfen◯") as "IDX".
            { rewrite lookup_app_l; [|lia]. done. }
            iDestruct (mono_list_idx_own_get i with "Hγfen◯'") as "IDX'"; [done|].
            iDestruct (mono_list_idx_agree with "IDX IDX'") as %<-. done. }

          apply COND in Hi' as H; [|lia]. destruct H as [H _]. iPureIntro. done. }

      iIntros (si' vs' hfen'si'). destruct rel_slot as [[si vs]|].
      * destruct (decide (si' = si)) as [->|NEQsi'si].
        -- rewrite lookup_insert.
           destruct (decide (i = length Hfen - 1)) as [->|NEQi].
           { rewrite LASTHfen in Hi. inversion Hi. subst hfen'. clear Hi.
             iExists _. iSplit; [done|]. rewrite hfen'si'.
             destruct (decide (vs `prefix_of` vs')) as [PRE|PRE]; [iPureIntro; done|].

             iDestruct "HFO" as "[_ BIG]".
             iDestruct (big_sepM_lookup with "BIG") as "H"; [exact hfen'si'|].
             iDestruct "H" as (?) "SeenSlot'".
             iEval (rewrite big_sepM_singleton) in "SeenSlot".
             iDestruct "SeenSlot" as (?) "SeenSlot".
             iDestruct (sbs.(SeenSlot_valid) with "SeenSlot SeenSlot'") as %[-> CASE].
             destruct CASE as [PRE'|PRE']; [done|]. iPureIntro. done. }

           iDestruct (big_sepL_lookup with "HFMono") as "H"; [exact LASTHfen|].
           iDestruct "H" as (?) "[Hγfen◯' [%Lelen %COND]]".

           iAssert (⌜ Hfen' !! i = Some hfen' ⌝)%I with "[-]" as %Hi'.
           { have [hfen'' Hi'] : is_Some (Hfen' !! i).
             { rewrite lookup_lt_is_Some. lia. }
             iDestruct (mono_list_idx_own_get i with "Hγfen◯") as "IDX".
             { rewrite lookup_app_l; [|lia]. done. }
             iDestruct (mono_list_idx_own_get i with "Hγfen◯'") as "IDX'"; [done|].
             iDestruct (mono_list_idx_agree with "IDX IDX'") as %<-. done. }

           apply COND in Hi' as H; [|lia]. destruct H as [_ H].
           apply H in hfen'si' as H'. destruct H' as [vs'' [hfenfsi PRE]]. rewrite hfenfsi.
           iExists _. iSplit; [done|]. destruct (decide (vs `prefix_of` vs'')) as [PRE'|PRE']; [done|].
           iDestruct "HFO" as "[_ BIG]".
           iDestruct (big_sepM_lookup with "BIG") as "H"; [exact hfenfsi|].
           iDestruct "H" as (?) "SeenSlot'".
           iEval (rewrite big_sepM_singleton) in "SeenSlot".
           iDestruct "SeenSlot" as (?) "SeenSlot".
           iDestruct (sbs.(SeenSlot_valid) with "SeenSlot SeenSlot'") as %[-> CASE].
           destruct CASE as [PRE''|PRE'']; [done|]. iPureIntro. etransitivity; done.
        -- rewrite lookup_insert_ne; [|done].
           destruct (decide (i = length Hfen - 1)) as [->|NEQi].
           { rewrite LASTHfen in Hi. inversion Hi. subst hfen'. clear Hi.
             iPureIntro. eexists. split; [done|]. done. }
           iDestruct (big_sepL_lookup with "HFMono") as "H"; [exact LASTHfen|].
           iDestruct "H" as (?) "[Hγfen◯' [%Lelen %COND]]".

           iAssert (⌜ Hfen' !! i = Some hfen' ⌝)%I with "[-]" as %Hi'.
           { have [hfen'' Hi'] : is_Some (Hfen' !! i).
             { rewrite lookup_lt_is_Some. lia. }
             iDestruct (mono_list_idx_own_get i with "Hγfen◯") as "IDX".
             { rewrite lookup_app_l; [|lia]. done. }
             iDestruct (mono_list_idx_own_get i with "Hγfen◯'") as "IDX'"; [done|].
             iDestruct (mono_list_idx_agree with "IDX IDX'") as %<-. done. }

           apply COND in Hi' as H; [|lia]. destruct H as [_ H].
           iPureIntro. eapply H. done.
      * destruct (decide (i = length Hfen - 1)) as [->|NEQi].
        { rewrite LASTHfen in Hi. inversion Hi. subst hfen'. clear Hi.
          iPureIntro. eexists. split; [done|]. done. }
        iDestruct (big_sepL_lookup with "HFMono") as "H"; [exact LASTHfen|].
        iDestruct "H" as (?) "[Hγfen◯' [%Lelen %COND]]".

        iAssert (⌜ Hfen' !! i = Some hfen' ⌝)%I with "[-]" as %Hi'.
        { have [hfen'' Hi'] : is_Some (Hfen' !! i).
          { rewrite lookup_lt_is_Some. lia. }
          iDestruct (mono_list_idx_own_get i with "Hγfen◯") as "IDX".
          { rewrite lookup_app_l; [|lia]. done. }
          iDestruct (mono_list_idx_own_get i with "Hγfen◯'") as "IDX'"; [done|].
          iDestruct (mono_list_idx_agree with "IDX IDX'") as %<-. done. }

        apply COND in Hi' as H; [|lia]. destruct H as [_ H].
        iPureIntro. eapply H. done.
    + iApply big_sepL_snoc. iFrame "HFR". iSplitR; last iSplitL.
      * iPureIntro. subst hfen. simpl. lia.
      * destruct (le_lt_dec hfenf.(ge_no) gidx) as [LE|LT].
        -- iDestruct "Res@sc" as "[H _]".
           iExists omog,geidx,gev. rewrite -!sc_sep. iFrame "H omog◯@sc".
           subst hfen. simpl. rewrite Nat.max_r; [|lia]. rewrite EQgidx. iFrame "Pure@sc".
        -- rewrite (_: hfen.(ge_no) = hfenf.(ge_no)); [|subst hfen; simpl; lia].
           iEval (rewrite /Seen -sc_sep) in "HFO@sc". iDestruct "HFO@sc" as "[H _]". iFrame "H".
      * subst hfen. simpl. destruct rel_slot as [[si vs]|].
        -- destruct (hfenf.(slot_obs) !! si) as [vs'|] eqn:Hsi.
           ++ destruct (decide (vs `prefix_of` vs')) as [PRE|PRE].
              ** rewrite -{2}insert_delete_insert big_sepM_insert; [|by rewrite lookup_delete].
                 rewrite -!sc_sep. iDestruct "HFO@sc" as "[_ H]".
                 iEval (rewrite -(insert_delete hfenf.(slot_obs) si vs'); [|done]) in "H".
                 iEval (rewrite big_sepM_insert; [|by rewrite lookup_delete]) in "H".
                 iEval (rewrite -sc_sep) in "H". iFrame "H".
              ** rewrite -{2}insert_delete_insert big_sepM_insert; [|by rewrite lookup_delete].
                 rewrite -!sc_sep. iSplitL.
                 { iDestruct "Res@sc" as "[_ H]". iFrame "H". }
                 iDestruct "HFO@sc" as "[_ H]".
                 iEval (rewrite -(insert_delete hfenf.(slot_obs) si vs'); [|done]) in "H".
                 iEval (rewrite big_sepM_insert; [|by rewrite lookup_delete]) in "H".
                 iEval (rewrite -sc_sep) in "H". iDestruct "H" as "[_ H]". iFrame "H".
           ++ rewrite big_sepM_insert; [|done]. rewrite -!sc_sep.
              iDestruct "HFO@sc" as "[_ H]". iFrame "H".
              iDestruct "Res@sc" as "[_ H']". iFrame "H'".
        -- iEval (rewrite /Seen -sc_sep) in "HFO@sc".
           iDestruct "HFO@sc" as "[_ H]". iFrame "H".
    + iSplitL.
      * destruct (le_lt_dec hfenf.(ge_no) gidx) as [LE|LT].
        -- subst hfen. simpl. rewrite Nat.max_r; [|lia]. rewrite EQgidx.
           repeat iExists _. iFrame "omog◯ ⊒gev". iPureIntro. done.
        -- subst hfen. simpl. rewrite Nat.max_l; [|lia].
           iDestruct "HFO" as "[H _]". iFrame "H".
      * subst hfen. simpl. destruct rel_slot as [[si vs]|].
        -- destruct (hfenf.(slot_obs) !! si) as [vs'|] eqn:hfenfsi.
           ++ rewrite -{2}insert_delete_insert big_sepM_insert; [|by rewrite lookup_delete].
              iDestruct "HFO" as "[_ BIG]".
              iEval (rewrite -(insert_delete hfenf.(slot_obs) si vs'); [|done]) in "BIG".
              iEval (rewrite big_sepM_insert; [|by rewrite lookup_delete]) in "BIG".
              iDestruct "BIG" as "[H BIG]". iFrame "BIG".

              destruct (decide (vs `prefix_of` vs')) as [PRE|PRE].
              ** iFrame "H".
              ** iEval (rewrite big_sepM_singleton) in "SeenSlot". iFrame "SeenSlot".
           ++ rewrite big_sepM_insert; [|done].
              iDestruct "HFO" as "[_ H]". iFrame "H".
              iEval (rewrite big_sepM_singleton) in "SeenSlot".
              iFrame "SeenSlot".
        -- iDestruct "HFO" as "[_ H]". iFrame "H".
    + iPureIntro. subst hfen. simpl. split; [lia|]. destruct rel_slot as [[si vs]|]; [|done].
      rewrite lookup_insert. eexists. split; [done|].
      destruct (hfenf.(slot_obs) !! si) as [vs'|] eqn:hfenfsi; [|done].
      destruct (decide (vs `prefix_of` vs')) as [PRE|PRE]; done.
Qed.

(* A variant of `SlotBag_SeenSlot` rule (in `gpfsl-examples/slmr/spec_slot_bag_onat.v`)
   which allows us to apply it even when `SeenSlot` is under a view-at modality. *)
Lemma SlotBag_SeenSlot_obj γsb lBag sbvmap slist slot si vs Vb :
  sbs.(SlotBag) γsb lBag sbvmap slist -∗
  @{Vb} sbs.(SeenSlot) γsb lBag slot si vs -∗
  ⌜ slist !! si = Some slot ∧ (∃ vs', sbvmap !! slot = Some vs' ∧ vs `prefix_of` vs') ⌝.
Proof.
  iIntros "SlotBag #SeenSlot".
  iDestruct (view_at_objective_iff _ Vb with "SlotBag") as "SlotBag".
  iCombine "SlotBag SeenSlot" as "Res".
  iApply (view_at_objective_iff _ Vb).
  iApply (view_at_mono with "Res"); [done|].
  iIntros "[SlotBag SeenSlot]".
  iApply (sbs.(SlotBag_SeenSlot) with "SlotBag SeenSlot").
  Unshelve. apply _.
Qed.

(* A variant of `SlotBag_SeenSlot` rule (in `gpfsl-examples/slmr/spec_slot_bag_onat.v`)
   which allows us to apply it even when `SeenSlot` is under a view-at modality. *)
Lemma SlotBag_SeenSlot_obj' γsb lBag sbvmap slist slot si vs :
  sbs.(SlotBag) γsb lBag sbvmap slist -∗
  (∃ Vb, @{Vb} sbs.(SeenSlot) γsb lBag slot si vs) -∗
  ⌜ slist !! si = Some slot ∧ (∃ vs', sbvmap !! slot = Some vs' ∧ vs `prefix_of` vs') ⌝.
Proof.
  iIntros "SlotBag [%Vb #SeenSlot]".
  iApply (SlotBag_SeenSlot_obj with "SlotBag SeenSlot").
Qed.

End rcu_def_lemma.
