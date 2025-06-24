From gpfsl.examples Require Import sflib.

From stdpp Require Import namespaces.

From gpfsl.logic Require Import logatom.

From gpfsl.examples.omo Require Export omo.

Require Import iris.prelude.options.

Local Open Scope nat_scope.

Inductive skiplist_event := Init | Insert | Delete | Lookup (b : bool).
Global Instance skiplist_event_inhabited : Inhabited skiplist_event := populate Init.
Definition per_key_state := (bool * view)%type.

Local Notation history := (history skiplist_event).
Implicit Types (E : history) (st : per_key_state).

Inductive per_key_step : ∀ (e : event_id) (eV : omo_event skiplist_event) st st', Prop :=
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

Global Instance skiplist_interpretable : Interpretable skiplist_event per_key_state :=
  {
    init := (false, ∅);
    step := per_key_step
  }.

(* Generates a sequence [m, m+1, m+2, ..., M] *)
Definition Zseq (m M : Z) : list Z := (λ n, (Z.of_nat n + m)%Z) <$> seq 0 (Z.to_nat (M - m + 1)%Z).

(* γg: ghost name for each skiplist object *)
Definition KeyT Σ : Type :=
  ∀ (γg : gname) (l : loc) (k : Z) (E : history), vProp Σ.
Definition SeenKeyT Σ : Type :=
  ∀ (N : namespace) (γg : gname) (l : loc) (k : Z) (M : eView), vProp Σ.
Definition MaxLevelT Σ : Type :=
  ∀ (γg : gname) (ML : nat), vProp Σ.

Definition skiplist_new_spec' {Σ} `{!noprolG Σ}
  (skiplist_new' : val) (Key : KeyT Σ) (SeenKey : SeenKeyT Σ) (MaxLevel : MaxLevelT Σ) : Prop :=
  ∀ N tid (lb ub : Z) (ML : nat) V,
  (lb < ub)%Z →
  {{{ ⊒V }}}
    skiplist_new' [ #lb; #ub; #ML] @ tid; ⊤
  {{{ γg (l: loc) V', RET #l;
      let eVinit := mkOmoEvent Init V' {[ 0%nat ]} in
      let E := [eVinit] in
      ⊒V' ∗ ⌜ V ⊑ V' ⌝ ∗ MaxLevel γg ML ∗
      [∗ list] k ∈ Zseq (lb + 1) (ub - 1),
        Key γg l k E ∗
        SeenKey N γg l k {[ 0 ]} }}}.

Definition skiplist_contains_spec' {Σ} `{!noprolG Σ}
  (skiplist_contains' : val) (Key : KeyT Σ) (SeenKey : SeenKeyT Σ) (MaxLevel : MaxLevelT Σ) : Prop :=
  ∀ N (DISJ: N ## histN) (l: loc) tid γg (V: view) (M: eView) (key: Z) (ML: nat),
  (* PRIVATE PRE *)
  ⊒V -∗
  SeenKey N γg l key M -∗
  MaxLevel γg ML -∗
  (* PUBLIC PRE *)
  <<< ∀ E, Key γg l key E >>>
    skiplist_contains' [ #l; #ML; #key] @ tid; ↑N
  <<< ∃ (b: bool) V',
      let e := length E in
      let M' := {[e]} ∪ M in
      let eVenq := mkOmoEvent (Lookup b) V' M' in
      let E' := E ++ [eVenq] in
      (* PUBLIC POST *)
      ⊒V' ∗ Key γg l key E' ∗ SeenKey N γg l key M' ∗ ⌜ V ⊑ V' ⌝,
      RET #b, emp >>>
  .

Definition skiplist_insert_spec' {Σ} `{!noprolG Σ}
  (skiplist_insert' : val) (Key : KeyT Σ) (SeenKey : SeenKeyT Σ) (MaxLevel : MaxLevelT Σ) : Prop :=
  ∀ N (DISJ: N ## histN) (l: loc) tid γg (V: view) (M: eView) (key: Z) (ML TL : nat) (LeMLTL : TL ≤ ML),
  (* PRIVATE PRE *)
  ⊒V -∗
  SeenKey N γg l key M -∗
  MaxLevel γg ML -∗
  (* PUBLIC PRE *)
  <<< ∀ E, Key γg l key E >>>
    skiplist_insert' [ #l; #ML; #key; #TL] @ tid; ↑N
  <<< ∃ (b: bool) V',
      let e := length E in
      let M' := {[e]} ∪ M in
      let eVenq := mkOmoEvent (if b then Insert else Lookup true) V' M' in
      let E' := E ++ [eVenq] in
      (* PUBLIC POST *)
      ⊒V' ∗ Key γg l key E' ∗ SeenKey N γg l key M' ∗ ⌜ V ⊑ V' ⌝,
      RET #b, emp >>>
  .

Definition skiplist_delete_spec' {Σ} `{!noprolG Σ}
  (skiplist_delete' : val) (Key : KeyT Σ) (SeenKey : SeenKeyT Σ) (MaxLevel : MaxLevelT Σ) : Prop :=
  ∀ N (DISJ: N ## histN) (l: loc) tid γg (V: view) (M: eView) (key: Z) (ML : nat),
  (* PRIVATE PRE *)
  ⊒V -∗
  SeenKey N γg l key M -∗
  MaxLevel γg ML -∗
  (* PUBLIC PRE *)
  <<< ∀ E, Key γg l key E >>>
    skiplist_delete' [ #l; #ML; #key] @ tid; ↑N
  <<< ∃ (b: bool) V',
      let e := length E in
      let M' := {[e]} ∪ M in
      let eVenq := mkOmoEvent (if b then Delete else Lookup false) V' M' in
      let E' := E ++ [eVenq] in
      (* PUBLIC POST *)
      ⊒V' ∗ Key γg l key E' ∗ SeenKey N γg l key M' ∗ ⌜ V ⊑ V' ⌝,
      RET #b, emp >>>
  .

Record skiplist_spec {Σ} `{!noprolG Σ} := SkiplistSpec {
  (** operations *)
  skiplist_new : val;
  skiplist_contains : val;
  skiplist_insert : val;
  skiplist_delete : val;

  (** predicates *)
  Key : KeyT Σ;
  SeenKey : SeenKeyT Σ;
  MaxLevel : MaxLevelT Σ;

  (** predicates properties *)
  Key_Objective : ∀ γg l key E, Objective (Key γg l key E);
  Key_Timeless : ∀ γg l key E, Timeless (Key γg l key E);
  SeenKey_Persistent :
    ∀ N γg l M key, Persistent (SeenKey N γg l M key);
  MaxLevel_Persistent :
    ∀ γg ML, Persistent (MaxLevel γg ML);
  MaxLevel_Objective :
    ∀ γg ML, Objective (MaxLevel γg ML);
  Key_Linearizable : ∀ γg l key E, Key γg l key E -∗ ⌜ Linearizability E ⌝;

  (* operations specs *)
  skiplist_new_spec : skiplist_new_spec' skiplist_new Key SeenKey MaxLevel;
  skiplist_contains_spec : skiplist_contains_spec' skiplist_contains Key SeenKey MaxLevel;
  skiplist_insert_spec : skiplist_insert_spec' skiplist_insert Key SeenKey MaxLevel;
  skiplist_delete_spec : skiplist_delete_spec' skiplist_delete Key SeenKey MaxLevel;
}.

Arguments skiplist_spec _ {_} : assert.
Global Existing Instances Key_Objective Key_Timeless SeenKey_Persistent MaxLevel_Persistent MaxLevel_Objective.
