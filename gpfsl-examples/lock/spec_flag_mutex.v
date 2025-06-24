From gpfsl.logic Require Import proofmode invariants logatom.
From iris.prelude Require Import options.

Local Open Scope nat_scope.

Definition MutexT Σ : Type :=
  ∀ (γg : gname) (l : loc) (P : vProp Σ) (i : nat) (locked : bool), vProp Σ.

Definition flag_mutex_new_spec' {Σ} `{!noprolG Σ}
  (flag_mutex_new : val) (Mutex : MutexT Σ) : Prop :=
  ∀ (P : vProp Σ) tid,
  {{{ ▷ P }}}
    flag_mutex_new [] @ tid; ⊤
  {{{ γg (l: loc), RET #l; Mutex γg l P 0 false ∗ Mutex γg l P 1 false }}}.

Definition flag_mutex_try_acquire_spec' {Σ} `{!noprolG Σ}
  (flag_mutex_try_acquire : val) (Mutex : MutexT Σ) : Prop :=
  ∀ γg l P (i : nat) tid,
  {{{ Mutex γg l P i false }}}
    flag_mutex_try_acquire [ #(l >> i); #(l >> (1 - i))] @ tid; ⊤
  {{{ (b: bool), RET #b; Mutex γg l P i b ∗
      match b with | true => P | false => emp end }}}.

Definition flag_mutex_release_spec' {Σ} `{!noprolG Σ}
  (flag_mutex_release : val) (Mutex : MutexT Σ) : Prop :=
  ∀ γg l P (i : nat) tid,
  {{{ Mutex γg l P i true ∗ ▷ P }}}
    flag_mutex_release [ #(l >> i)] @ tid; ⊤
  {{{ RET #☠; Mutex γg l P i false }}}.

Record flag_mutex_spec {Σ} `{!noprolG Σ} := FlagMutexSpec {
  (* Operations *)
  flag_mutex_new : val;
  flag_mutex_try_acquire : val;
  flag_mutex_release : val;

  (* Predicates *)
  Mutex : MutexT Σ;

  (* Operation specifications *)
  flag_mutex_new_spec : flag_mutex_new_spec' flag_mutex_new Mutex;
  flag_mutex_try_acquire_spec : flag_mutex_try_acquire_spec' flag_mutex_try_acquire Mutex;
  flag_mutex_release_spec : flag_mutex_release_spec' flag_mutex_release Mutex;
}.

Arguments flag_mutex_spec _ {_} : assert.
