From gpfsl.logic Require Import proofmode invariants logatom.
From iris.prelude Require Import options.

Local Open Scope nat_scope.

Definition MutexT Σ : Type :=
  ∀ (γg : gname) (l : loc) (P : vProp Σ) (i : nat) (locked : bool), vProp Σ.

Definition peterson_new_spec' {Σ} `{!noprolG Σ}
  (peterson_new : val) (Mutex : MutexT Σ) : Prop :=
  ∀ (P : vProp Σ) tid,
  {{{ ▷ P }}}
    peterson_new [] @ tid; ⊤
  {{{ γg (l: loc), RET #l; Mutex γg l P 0 false ∗ Mutex γg l P 1 false }}}.

Definition peterson_acquire_spec' {Σ} `{!noprolG Σ}
  (peterson_acquire : val) (Mutex : MutexT Σ) : Prop :=
  ∀ γg l P (i : nat) tid,
  {{{ Mutex γg l P i false }}}
    peterson_acquire [ #l; #i] @ tid; ⊤
  {{{ RET #true; Mutex γg l P i true ∗ P }}}.

Definition peterson_release_spec' {Σ} `{!noprolG Σ}
  (peterson_release : val) (Mutex : MutexT Σ) : Prop :=
  ∀ γg l P (i : nat) tid,
  {{{ Mutex γg l P i true ∗ ▷ P }}}
    peterson_release [ #l; #i] @ tid; ⊤
  {{{ RET #☠; Mutex γg l P i false }}}.

Record peterson_spec {Σ} `{!noprolG Σ} := FlagMutexSpec {
  (* Operations *)
  peterson_new : val;
  peterson_acquire : val;
  peterson_release : val;

  (* Predicates *)
  Mutex : MutexT Σ;

  (* Operation specifications *)
  peterson_new_spec : peterson_new_spec' peterson_new Mutex;
  peterson_acquire_spec : peterson_acquire_spec' peterson_acquire Mutex;
  peterson_release_spec : peterson_release_spec' peterson_release Mutex;
}.

Arguments peterson_spec _ {_} : assert.
