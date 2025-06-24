From gpfsl.examples Require Import sflib.

From stdpp Require Import namespaces.

From gpfsl.logic Require Import logatom.

From gpfsl.examples.omo Require Export omo.

From gpfsl.logic Require Export lifting.

Require Import iris.prelude.options.

Local Open Scope nat_scope.

Inductive queue_event := Init | Insert | Delete | Lookup (b : bool).
Global Instance queue_event_inhabited : Inhabited queue_event := populate Init.
Definition per_key_state := (bool * view)%type.

Local Notation history := (history queue_event).
Implicit Types (E : history) (st : per_key_state).

Inductive per_key_step : ∀ (e : event_id) (eV : omo_event queue_event) st st', Prop :=
  | per_key_step_Init eV
      (EVENT : eV.(type) = Init)
      : per_key_step 0 eV (false, ∅) (false, eV.(sync))
  | per_key_step_Insert e eV V
      (EVENT : eV.(type) = Insert)
      (SYNC : V ⊑ eV.(sync))
      : per_key_step e eV (false, V) (true, eV.(sync))
  | per_key_step_Delete e eV V
      (EVENT : eV.(type) = Delete)
      (SYNC : V ⊑ eV.(sync))
      : per_key_step e eV (true, V) (false, eV.(sync))
  | per_key_step_Lookup e eV V b
      (EVENT : eV.(type) = Lookup b)
      (SYNC : V ⊑ eV.(sync))
      : per_key_step e eV (b, V) (b, V)
  .

Global Instance queue_interpretable : Interpretable queue_event per_key_state :=
  {
    init := (false, ∅);
    step := per_key_step
  }.

(* Generates a sequence [m, m+1, m+2, ..., M] *)
Definition Zseq (m M : Z) : list Z := (λ n, (Z.of_nat n + m)%Z) <$> seq 0 (Z.to_nat (M - m + 1)%Z).

(* γg: ghost name for each object *)
Definition KeyT Σ : Type :=
  ∀ (γg : gname) (l : loc) (k : Z) (E : history), vProp Σ.
Definition SeenKeyT Σ : Type :=
  ∀ (N : namespace) (γg : gname) (l : loc) (k : Z) (M : eView), vProp Σ.
Definition MaxLevelT Σ : Type :=
  ∀ (γg : gname) (ML : nat), vProp Σ.
(* Persistent knowledge of the domain of the key, which is from `lb` to `ub` (exclusive) *)
Definition KeyDomainT Σ : Type :=
  ∀ (γg : gname) (lb ub : Z), vProp Σ.

(* Insert an event `ev` to the per-key history `E` of key `key` *)
Definition AddEvent {Σ} (Key : KeyT Σ) (SeenKey : SeenKeyT Σ)
    (ev : queue_event) N γg l key E V (kM : gmap Z eView) : vProp Σ :=
  ∃ M V',
    let e := length E in
    let M' := {[e]} ∪ M in
    let eVenq := mkOmoEvent ev V' M' in
    let E' := E ++ [eVenq] in
    ⊒V' ∗ Key γg l key E' ∗ SeenKey N γg l key M' ∗ ⌜ kM !! key = Some M ∧ V ⊑ V' ⌝.

Definition queue_new_spec' {Σ} `{!noprolG Σ}
  (queue_new' : val) (Key : KeyT Σ) (SeenKey : SeenKeyT Σ) (MaxLevel : MaxLevelT Σ) (KeyDomain : KeyDomainT Σ) : Prop :=
  ∀ N tid (lb ub : Z) (ML : nat) V,
  (lb + 1 ≤ ub - 1)%Z →
  {{{ ⊒V }}}
    queue_new' [ #lb; #ub; #ML] @ tid; ⊤
  {{{ γg (l: loc) V', RET #l;
      let eVinit := mkOmoEvent Init V' {[ 0%nat ]} in
      let E := [eVinit] in
      ⊒V' ∗ ⌜ V ⊑ V' ⌝ ∗ MaxLevel γg ML ∗ KeyDomain γg lb ub ∗
      [∗ list] k ∈ Zseq (lb + 1) (ub - 1),
        Key γg l k E ∗
        SeenKey N γg l k {[ 0 ]} }}}.

Definition queue_insert_spec' {Σ} `{!noprolG Σ}
  (queue_insert' : val) (Key : KeyT Σ) (SeenKey : SeenKeyT Σ) (MaxLevel : MaxLevelT Σ) : Prop :=
  ∀ N (DISJ: N ## histN) (l: loc) tid γg (V: view) (M: eView) (key: Z) (ML TL : nat) (LeMLTL : TL ≤ ML),
  (* PRIVATE PRE *)
  ⊒V -∗
  SeenKey N γg l key M -∗
  MaxLevel γg ML -∗
  (* PUBLIC PRE *)
  <<< ∀ E, Key γg l key E >>>
    queue_insert' [ #l; #ML; #key; #TL] @ tid; ↑N
  <<< ∃ (b: bool) V',
      let e := length E in
      let M' := {[e]} ∪ M in
      let eVenq := mkOmoEvent (if b then Insert else Lookup true) V' M' in
      let E' := E ++ [eVenq] in
      (* PUBLIC POST *)
      ⊒V' ∗ Key γg l key E' ∗ SeenKey N γg l key M' ∗ ⌜ V ⊑ V' ⌝,
      RET #b, emp >>>
  .

Definition removeMin_spec' {Σ} `{!noprolG Σ}
  (removeMin' : val) (Key : KeyT Σ) (SeenKey : SeenKeyT Σ) (MaxLevel : MaxLevelT Σ) (KeyDomain : KeyDomainT Σ) : Prop :=
  ∀ N (DISJ: N ## histN) (l: loc) tid γg (lb ub : Z) (V: view) (kM: gmap Z eView) (ML: nat)
    (EQdomkM : dom kM = list_to_set (Zseq (lb + 1) (ub - 1))),
  (* PRIVATE PRE *)
  ⊒V -∗
  MaxLevel γg ML -∗
  KeyDomain γg lb ub -∗
  ([∗ map] k↦M ∈ kM, SeenKey N γg l k M) -∗
  (* PUBLIC PRE *)
  <<< ∀ kE, ⌜ dom kE = list_to_set (Zseq (lb + 1) (ub - 1)) ⌝ ∗ [∗ map] k↦E ∈ kE, Key γg l k E >>>
    removeMin' [ #l; #ML] @ tid; ↑N
  <<< ∃ (ol : loc) (b : bool) (key : Z),
      if b
      then ⌜ (lb < key < ub)%Z ⌝ ∗
        (* Successfully removed the minimal key `key` *)
        (* Insert
            `Lookup false` event to every per-key history of key less than `key`,
            `Delete` event to the per-key history of key `key` *)
        [∗ map] k↦E ∈ kE,
          if decide (k < key)%Z
          then AddEvent Key SeenKey (Lookup false) N γg l k E V kM
          else if decide (k = key)
          then AddEvent Key SeenKey Delete N γg l k E V kM
          else Key γg l k E
      else
        (* The queue is currently empty *)
        (* Insert `Lookup false` event to every per-key history *)
        [∗ map] k↦E ∈ kE, AddEvent Key SeenKey (Lookup false) N γg l k E V kM,
      RET #ol,
        (* Option structure containing the result *)
        (ol >> 0) ↦ #b ∗
        (ol >> 1) ↦ #key ∗
        ⎡ †ol…(Z.to_nat 2) ⎤ >>>.

Record priority_queue_spec {Σ} `{!noprolG Σ} := PriorityQueueSpec {
  (** operations *)
  queue_new : val;
  queue_insert : val;
  removeMin : val;

  (** predicates *)
  Key : KeyT Σ;
  SeenKey : SeenKeyT Σ;
  MaxLevel : MaxLevelT Σ;
  KeyDomain : KeyDomainT Σ;

  (** predicates properties *)
  Key_Objective : ∀ γg l key E, Objective (Key γg l key E);
  Key_Timeless : ∀ γg l key E, Timeless (Key γg l key E);
  SeenKey_Persistent :
    ∀ N γg l M key, Persistent (SeenKey N γg l M key);
  MaxLevel_Persistent :
    ∀ γg ML, Persistent (MaxLevel γg ML);
  MaxLevel_Objective :
    ∀ γg ML, Objective (MaxLevel γg ML);
  KeyDomain_Persistent :
    ∀ γg lb ub, Persistent (KeyDomain γg lb ub);
  KeyDomain_Objective :
    ∀ γg lb ub, Objective (KeyDomain γg lb ub);
  Key_Linearizable : ∀ γg l key E, Key γg l key E -∗ ⌜ Linearizability E ⌝;

  (* operations specs *)
  queue_new_spec : queue_new_spec' queue_new Key SeenKey MaxLevel KeyDomain;
  queue_insert_spec : queue_insert_spec' queue_insert Key SeenKey MaxLevel;
  removeMin_spec : removeMin_spec' removeMin Key SeenKey MaxLevel KeyDomain;
}.

Arguments priority_queue_spec _ {_} : assert.
Global Existing Instances Key_Objective Key_Timeless SeenKey_Persistent MaxLevel_Persistent MaxLevel_Objective
  KeyDomain_Persistent KeyDomain_Objective.
