From stdpp Require Export namespaces.
From gpfsl.lang Require Export notation.
From gpfsl.base_logic Require Import vprop.
From gpfsl.logic Require Import lifting logatom.
From gpfsl.examples.smr Require Export common.

From iris.prelude Require Import options.
Set Printing Projections.

(**
In RCU, the observation of actions done in a critical section C is transferred to
other threads who enter critical section at some moment that happens after the release of C.

Such actions, which we call "external events", can be anything.
The primary example of external events is modification of data structure nodes
(including but limited to detaching the node).
External event observation is generalization of [ty_unlinked],
so this spec does not use [ty_unlinked].

"Some moment that happens after the release of C" (aka grace period) is opaque to users.
The only guarantee provided at the start of a critical section C' is that either
(1) C' start happens after that moment
    (getting the observation of the external events in C), or
(2) objects retired in C will not be freed during C',
    i.e., C' has protection for such objects.

User can ensure that certain objects are protected in a critical section
by relating external events and retires.
The traversal specification wraps this base specification
for the common use case of traversing link-based data structures.

Single writer:
For a single writer (e.g., protected by a lock)
who does not use CS (because no one else can retire),
the observation is transferred via retire.
This is not supported yet.
*)

Definition SeenRetiredT Σ : Type :=
  ∀ (γd : gname) (a : aid), vProp Σ.

Definition RetiredInfoT Σ : Type :=
  ∀ (γd : gname) (a : aid) (P : vProp Σ), vProp Σ.

Definition BaseDomainT Σ (N : namespace) : Type :=
  ∀ (γd : gname) (d : loc), vProp Σ.

Definition InactiveT Σ : Type :=
  ∀ (γd : gname) (g : loc), vProp Σ.

(**
- [γg]: Name of the current critical section.
- [rV]: "retire view".
  Set of [aid]s whose retire happens before the start of this CS.
- [G]: Map from protected pointer to [aid]
*)
Definition BaseGuardT Σ (N : namespace) : Type :=
  ∀ (γd : gname)
    (γg : gname)
    (g : loc)
    (rV : gset aid)
    (G : gmap loc aid),
    vProp Σ.

(** The node is protected in the critical section [γd]. *)
Definition BaseGuardedBlockInfoT Σ `{noprolG Σ} (N : namespace) : Type :=
  ∀ (γd : gname) (γg : gname) (l : loc) (a : aid) (ty : type Σ), vProp Σ.

(**
- [R]: All retired [aid].
*)
Definition RcuAuthT Σ : Type :=
  ∀ (γd : gname) (R : gset aid), vProp Σ.

Section base_spec.
Context {Σ} `{!noprolG Σ} (N : namespace).
Variables
  (rcu_domain_new : val)
  (rcu_domain_retire : val)
  (rcu_domain_do_reclamation : val)
  (guard_new : val)
  (guard_activate : val)
  (guard_deactivate : val)
  (guard_drop : val).
Variables
  (RcuDomain : BaseDomainT Σ N)
  (BlockInfo : BlockInfoT Σ N)
  (RetirePerm : RetirePermT Σ)
  (RcuAuth : RcuAuthT Σ)
  (BaseInactive : InactiveT Σ)
  (BaseGuard : BaseGuardT Σ N)
  (BaseGuardedBlockInfo : BaseGuardedBlockInfoT Σ N)
  (SeenRetired : SeenRetiredT Σ)
  (RetiredInfo : RetiredInfoT Σ)
  .

Definition rcu_domain_new_spec' : Prop :=
  ∀ tid,
  {{{ True }}}
    rcu_domain_new [] @ tid; ⊤
  {{{ (γd : gname) d, RET #d; RcuDomain γd d ∗ RcuAuth γd ∅ }}}.

Definition RcuDomain_register' : Prop :=
  ∀ (ty : type Σ) (A : gset aid) (Rest : aid → vProp Σ) (l : loc) E E' γd d R,
  E' ## ↑N →
  ↑N ⊆ E →
  E' ⊆ E →
  RcuDomain γd d -∗
  RcuAuth γd R -∗
  ⎡ †l…(ty.(ty_size)) ⎤ -∗
  (∀ a, ⌜a ∉ A⌝ ={E'}=∗ ty.(ty_res) l a ∗ Rest a)
  ={E}=∗
  ∃ a, ⌜a ∉ A⌝ ∗
    RcuAuth γd R ∗
    BlockInfo γd l a ty ∗
    RetirePerm γd a ∗
    Rest a
  .

Definition guard_new_spec' : Prop :=
  ∀ γd d tid,
  RcuDomain γd d -∗
  {{{ True }}}
    guard_new [ #d] @ tid; ⊤
  {{{ (g : loc), RET #g; BaseInactive γd g }}}.

Definition guard_activate_spec' : Prop :=
  ∀ γd g tid,
  {{{ BaseInactive γd g }}}
    guard_activate [ #g] @ tid; ⊤
  {{{ γg rV, RET #☠; BaseGuard γd γg g rV ∅ }}}.

Definition rcu_auth_guard_subset' :=
  ∀ E γd R γg g rV G,
  ↑N ⊆ E →
  RcuAuth γd R -∗
  BaseGuard γd γg g rV G
  ={E}=∗
  RcuAuth γd R ∗
  BaseGuard γd γg g rV G ∗
  ⌜ rV ⊆ R ⌝.

(** User does case analysis on whether [a] has been protected by the guard. *)
Definition Guard_protected' :=
  ∀ E γd l a ty γg g rV G,
  ↑N ⊆ E →
  a ∉ rV →
  BaseGuard γd γg g rV G -∗
  BlockInfo γd l a ty
  ={E}=∗
  BaseGuard γd γg g rV (<[l := a]> G) ∗
  BaseGuardedBlockInfo γd γg l a ty ∗
  ⌜is_Some (G !! l) → G !! l = Some a⌝
  .

Definition Guard_not_retired' :=
  ∀ E γd a γg g rV G,
  ↑N ⊆ E →
  BaseGuard γd γg g rV G -∗
  RetirePerm γd a
  ={E}=∗
  BaseGuard γd γg g rV G ∗
  RetirePerm γd a ∗
  ⌜a ∉ rV⌝.

Definition Guard_seen_retired' :=
  ∀ γd a γg g rV G,
  a ∈ rV →
  BaseGuard γd γg g rV G -∗
  SeenRetired γd a.

Definition Guard_acc' : Prop :=
  ∀ ty E γd γg g rV G l a,
  ↑N ⊆ E →
  BaseGuardedBlockInfo γd γg l a ty -∗
  BaseGuard γd γg g rV G ={E,E∖↑N}=∗
  ∃ V, ⊔{V} ▷ ty.(ty_res) l a ∗
      (⊔{V} ▷ ty.(ty_res) l a ={E∖↑N,E}=∗ BaseGuard γd γg g rV G).

Definition Guard_RetirePerm_agree' : Prop :=
  ∀ γd γg g rV G l a1 a2 ty1 ty2,
  BaseGuardedBlockInfo γd γg l a1 ty1 -∗
  BaseGuard γd γg g rV G -∗
  BlockInfo γd l a2 ty2 -∗
  RetirePerm γd a2 -∗
  ⌜a1 = a2⌝.

Definition GuardedBlockInfo_agree' : Prop :=
  ∀ γd γg l a1 a2 ty1 ty2,
  BaseGuardedBlockInfo γd γg l a1 ty1 -∗
  BaseGuardedBlockInfo γd γg l a2 ty2 -∗
  ⌜ a1 = a2 ⌝.

Definition guard_deactivate_spec' : Prop :=
  ∀ γd γg g rV G tid,
  {{{ BaseGuard γd γg g rV G }}}
    guard_deactivate [ #g] @ tid; ⊤
  {{{ RET #☠; BaseInactive γd g }}}.

Definition guard_drop_spec' : Prop :=
  ∀ γd γg g rV G tid,
  {{{ BaseGuard γd γg g rV G }}}
    guard_drop [ #g] @ tid; ⊤
  {{{ RET #☠; True }}}.

Definition guard_drop_inactive_spec' : Prop :=
  ∀ γd g tid,
  {{{ BaseInactive γd g }}}
    guard_drop [ #g] @ tid; ⊤
  {{{ RET #☠; True }}}.

(* Note that it does not take [ty_unlinked]. *)
Definition rcu_domain_retire_spec' : Prop :=
  ∀ (P : vProp Σ) (Res : vProp Σ) sz γd d ty l a tid,
  sz = ty.(ty_size) →
  RcuDomain γd d -∗
  BlockInfo γd l a ty -∗
  RetirePerm γd a -∗
  P -∗
  ▷ Res -∗ (* `rcu_domain_retire` will remove the later modality of `R`, which is needed when verifying traversal spec *)
  <<< ∀ R, RcuAuth γd R >>>
    rcu_domain_retire [ #d; #l; #sz] @ tid; ↑N
  <<< RcuAuth γd ({[a]} ∪ R) ∗ RetiredInfo γd a P ∗ SeenRetired γd a, RET #☠ , Res >>>.

Definition rcu_domain_do_reclamation_spec' : Prop :=
  ∀ γd d tid,
  RcuDomain γd d -∗
  {{{ True }}}
    rcu_domain_do_reclamation [ #d] @ tid; ⊤
  {{{ RET #☠; True }}}.

Definition SeenRetired_RetiredInfo' : Prop :=
  ∀ γd a P,
    SeenRetired γd a -∗
    RetiredInfo γd a P -∗
    P.

End base_spec.

Record rcu_code : Type := RCUCode {
  rcu_domain_new : val;
  rcu_domain_retire : val;
  rcu_domain_do_reclamation : val;
  guard_new : val;
  guard_activate : val;
  guard_deactivate : val;
  guard_drop : val;
}.

Record rcu_base_spec {Σ} `{!noprolG Σ} {N : namespace} : Type := RCUBaseSpec {
  rcu_spec_code :> rcu_code;

  RcuDomain : BaseDomainT Σ N;
  BlockInfo : BlockInfoT Σ N;
  RetirePerm : RetirePermT Σ;
  RcuAuth : RcuAuthT Σ;
  BaseInactive : InactiveT Σ;
  BaseGuard : BaseGuardT Σ N;
  BaseGuardedBlockInfo : BaseGuardedBlockInfoT Σ N;
  SeenRetired : SeenRetiredT Σ;
  RetiredInfo : RetiredInfoT Σ;

  RcuDomain_Persistent : ∀ γd d, Persistent (RcuDomain γd d);
  RcuAuth_Timeless : ∀ γd R, Timeless (RcuAuth γd R);
  RcuAuth_Objective : ∀ γd R, Objective (RcuAuth γd R);
  BlockInfo_Persistent : ∀ γd l a ty, Persistent (BlockInfo γd l a ty);
  RetirePerm_Objective : ∀ γd a, Objective (RetirePerm γd a);
  RetirePerm_Timeless : ∀ γd a, Timeless (RetirePerm γd a);
  BaseGuardedBlockInfo_Persistent : ∀ γd γg l a ty, Persistent (BaseGuardedBlockInfo γd γg l a ty);
  SeenRetired_Persistent : ∀ γd e, Persistent (SeenRetired γd e);
  RetiredInfo_Persistent : ∀ γd a P, Persistent P → Persistent (RetiredInfo γd a P);
  RetiredInfo_Objective : ∀ γd a P, Objective (RetiredInfo γd a P);
  RetiredInfo_Timeless : ∀ γd a P, Timeless P → Timeless (RetiredInfo γd a P);

  rcu_domain_new_spec : rcu_domain_new_spec' N rcu_spec_code.(rcu_domain_new) RcuDomain RcuAuth;
  RcuDomain_register : RcuDomain_register' N RcuDomain BlockInfo RetirePerm RcuAuth;
  guard_new_spec : guard_new_spec' N rcu_spec_code.(guard_new) RcuDomain BaseInactive;
  guard_activate_spec : guard_activate_spec' N rcu_spec_code.(guard_activate) BaseInactive BaseGuard;
  rcu_auth_guard_subset: rcu_auth_guard_subset' N RcuAuth BaseGuard;
  Guard_not_retired : Guard_not_retired' N RetirePerm BaseGuard;
  Guard_seen_retired : Guard_seen_retired' N BaseGuard SeenRetired;
  Guard_protected : Guard_protected' N BlockInfo BaseGuard BaseGuardedBlockInfo;
  Guard_acc : Guard_acc' N BaseGuard BaseGuardedBlockInfo;
  Guard_RetirePerm_agree : Guard_RetirePerm_agree' N BlockInfo RetirePerm BaseGuard BaseGuardedBlockInfo;
  GuardedBlockInfo_agree : GuardedBlockInfo_agree' N BaseGuardedBlockInfo;
  guard_deactivate_spec : guard_deactivate_spec' N rcu_spec_code.(guard_deactivate) BaseInactive BaseGuard;
  guard_drop_spec : guard_drop_spec' N rcu_spec_code.(guard_drop) BaseGuard;
  guard_drop_inactive_spec : guard_drop_inactive_spec' rcu_spec_code.(guard_drop) BaseInactive;
  rcu_domain_retire_spec : rcu_domain_retire_spec' N rcu_spec_code.(rcu_domain_retire) RcuDomain BlockInfo RetirePerm RcuAuth SeenRetired RetiredInfo;
  rcu_domain_do_reclamation_spec : rcu_domain_do_reclamation_spec' N rcu_spec_code.(rcu_domain_do_reclamation) RcuDomain;
  SeenRetired_RetiredInfo : SeenRetired_RetiredInfo' SeenRetired RetiredInfo;
}.

Global Arguments rcu_base_spec _ {_} _ : assert.
Global Existing Instances
  RcuDomain_Persistent
  RcuAuth_Timeless
  RcuAuth_Objective
  BlockInfo_Persistent
  RetirePerm_Objective
  RetirePerm_Timeless
  BaseGuardedBlockInfo_Persistent
  SeenRetired_Persistent
  RetiredInfo_Persistent
  RetiredInfo_Objective
  RetiredInfo_Timeless
  .
