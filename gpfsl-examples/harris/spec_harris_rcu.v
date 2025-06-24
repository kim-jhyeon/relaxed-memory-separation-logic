From gpfsl.examples Require Import sflib.

From stdpp Require Import namespaces.

From gpfsl.logic Require Import logatom.

From gpfsl.examples.omo Require Export omo.
From gpfsl.examples.harris Require Export code_harris_find_rcu code_harris_michael_find_rcu code_harris_herlihy_shavit_find_rcu.
From gpfsl.examples.smr Require Import rcu.traversal_spec.

Require Import iris.prelude.options.

Local Open Scope nat_scope.

Inductive harris_event := Init | Insert | Delete | Lookup (b : bool).
Global Instance harris_event_inhabited : Inhabited (harris_event) := populate Init.
Definition per_key_state := (bool * view)%type.

Local Notation history := (history harris_event).
Implicit Types (E : history) (st : per_key_state).

Inductive per_key_step : ∀ (e : event_id) (eV : omo_event harris_event) st st', Prop :=
  | per_key_step_Init eV
      (EVENT : eV.(omo_event.type) = Init)
      : per_key_step 0 eV (false, ∅) (false, eV.(sync))
  | per_key_step_Insert e eV V
      (EVENT : eV.(omo_event.type) = Insert)
      (SYNC : V ⊑ eV.(sync))
      : per_key_step e eV (false, V) (true, eV.(sync))
  | per_key_step_Delete e eV V
      (EVENT : eV.(omo_event.type) = Delete)
      (SYNC : V ⊑ eV.(sync))
      : per_key_step e eV (true, V) (false, eV.(sync))
  | per_key_step_Lookup b e eV V
      (EVENT : eV.(omo_event.type) = Lookup b)
      (SYNC : V ⊑ eV.(sync))
      : per_key_step e eV (b, V) (b, V)
  .

Global Instance harris_interpretable : Interpretable harris_event per_key_state :=
  {
    init := (false, ∅);
    step := per_key_step
  }.

(* Generates a sequence [m, m+1, m+2, ..., M] *)
Definition Zseq (m M : Z) : list Z := (λ n, (Z.of_nat n + m)%Z) <$> seq 0 (Z.to_nat (M - m + 1)%Z).

(* γg: ghost name for each harris list object *)
Definition KeyT Σ : Type :=
  ∀ (γg : gname) (l : loc) (k : Z) (E : history), vProp Σ.
Definition SeenKeyT Σ (N : namespace) : Type :=
  ∀ (γg γd : gname) (l : loc) (k : Z) (M : eView), vProp Σ.

Definition harris_new_spec' {Σ N rcuN} `{!noprolG Σ}
  (harris_new : val) (Key : KeyT Σ) (SeenKey : SeenKeyT Σ N) (rcu : rcu_traversal_spec Σ rcuN) : Prop :=
  ∀ γd d tid (lb ub : Z) V,
  (lb < ub)%Z →
  {{{ ⊒V ∗ rcu.(RcuDomain) γd d }}}
    harris_new [ #lb; #ub; #d] @ tid; ⊤
  {{{ γg (l: loc) V', RET #l;
      let eVinit := mkOmoEvent Init V' {[ 0%nat ]} in
      let E := [eVinit] in
      ⊒V' ∗ ⌜ V ⊑ V' ⌝ ∗
      [∗ list] k ∈ Zseq (lb + 1) (ub - 1),
        Key γg l k E ∗
        SeenKey γg γd l k {[ 0 ]} }}}.

Definition harris_lookup_spec' {Σ N rcuN} `{!noprolG Σ}
  (harris_lookup' : val) (Key : KeyT Σ) (SeenKey : SeenKeyT Σ N) (rcu : rcu_traversal_spec Σ rcuN) : Prop :=
  ∀ γd (l g : loc) tid γg (V: view) (M : eView) (key: Z),
  (* PRIVATE PRE *)
  ⊒V -∗
  SeenKey γg γd l key M -∗
  rcu.(Inactive) γd g -∗
  (* PUBLIC PRE *)
  <<< ∀ E, Key γg l key E >>>
    harris_lookup' [ #l; #key; #g] @ tid; ↑N
  <<< ∃ (b: bool) V',
      let e := length E in
      let M' := {[e]} ∪ M in
      let eVenq := mkOmoEvent (Lookup b) V' M' in
      let E' := E ++ [eVenq] in
      (* PUBLIC POST *)
      ⊒V' ∗ Key γg l key E' ∗ SeenKey γg γd l key M' ∗ ⌜ V ⊑ V' ⌝,
      RET #b, rcu.(Inactive) γd g >>>
  .

Definition harris_insert_spec' {Σ N rcuN} `{!noprolG Σ}
  (harris_insert' : val) (Key : KeyT Σ) (SeenKey : SeenKeyT Σ N) (rcu : rcu_traversal_spec Σ rcuN) : Prop :=
  ∀ γd (l g : loc) tid γg (V: view) (M: eView) (key: Z),
  (* PRIVATE PRE *)
  ⊒V -∗
  SeenKey γg γd l key M -∗
  rcu.(Inactive) γd g -∗
  (* PUBLIC PRE *)
  <<< ∀ E, Key γg l key E >>>
    harris_insert' [ #l; #key; #g] @ tid; ↑N
  <<< ∃ (b: bool) V',
      let e := length E in
      let M' := {[e]} ∪ M in
      let eVenq := mkOmoEvent (if b then Insert else Lookup true) V' M' in
      let E' := E ++ [eVenq] in
      (* PUBLIC POST *)
      ⊒V' ∗ Key γg l key E' ∗ SeenKey γg γd l key M' ∗ ⌜ V ⊑ V' ⌝,
      RET #b, rcu.(Inactive) γd g >>>
  .

Definition harris_delete_spec' {Σ N rcuN} `{!noprolG Σ}
  (harris_delete' : val) (Key : KeyT Σ) (SeenKey : SeenKeyT Σ N) (rcu : rcu_traversal_spec Σ rcuN) : Prop :=
  ∀ γd (l g : loc) tid γg (V: view) (M: eView) (key : Z),
  (* PRIVATE PRE *)
  ⊒V -∗
  SeenKey γg γd l key M -∗
  rcu.(Inactive) γd g -∗
  (* PUBLIC PRE *)
  <<< ∀ E, Key γg l key E >>>
    harris_delete' [ #l; #key; #g] @ tid; ↑N
  <<< ∃ (b: bool) V',
      let e := length E in
      let M' := {[e]} ∪ M in
      let eVenq := mkOmoEvent (if b then Delete else Lookup false) V' M' in
      let E' := E ++ [eVenq] in
      (* PUBLIC POST *)
      ⊒V' ∗ Key γg l key E' ∗ SeenKey γg γd l key M' ∗ ⌜ V ⊑ V' ⌝,
      RET #b, rcu.(Inactive) γd g >>>
  .

Record harris_spec {Σ N rcuN} `{!noprolG Σ} {rcu : rcu_traversal_spec Σ rcuN} := HarrisSpec {
  (** operations *)
  harris_new : val;
  harris_lookup : val → val;
  harris_insert : val → val;
  harris_delete : val → val;

  (** predicates *)
  Key : KeyT Σ;
  SeenKey : SeenKeyT Σ N;

  (** predicates properties *)
  Key_Objective : ∀ γg l key E, Objective (Key γg l key E);
  Key_Timeless : ∀ γg l key E, Timeless (Key γg l key E);
  SeenKey_Persistent : ∀ γg γd l key M, Persistent (SeenKey γg γd l key M);
  Key_Linearizable : ∀ γg l key E, Key γg l key E -∗ ⌜ Linearizability E ⌝;

  (* operations specs *)
  harris_new_spec : harris_new_spec' harris_new Key SeenKey rcu;

  (* Harris list specs *)
  harris_lookup_spec : harris_lookup_spec' (harris_lookup (harris_find rcu)) Key SeenKey rcu;
  harris_insert_spec : harris_insert_spec' (harris_insert (harris_find rcu)) Key SeenKey rcu;
  harris_delete_spec : harris_delete_spec' (harris_delete (harris_find rcu)) Key SeenKey rcu;

  (* Harris-Michael list specs *)
  harris_michael_lookup_spec : harris_lookup_spec' (harris_lookup (harris_michael_find rcu)) Key SeenKey rcu;
  harris_michael_insert_spec : harris_insert_spec' (harris_insert (harris_michael_find rcu)) Key SeenKey rcu;
  harris_michael_delete_spec : harris_delete_spec' (harris_delete (harris_michael_find rcu)) Key SeenKey rcu;

  (* Wait-free traversal spec *)
  harris_herlihy_shavit_lookup_spec : harris_lookup_spec' (harris_lookup harris_herlihy_shavit_find) Key SeenKey rcu;
}.

Arguments harris_spec _ _ _ {_} _ : assert.
Global Existing Instances Key_Objective Key_Timeless SeenKey_Persistent.
