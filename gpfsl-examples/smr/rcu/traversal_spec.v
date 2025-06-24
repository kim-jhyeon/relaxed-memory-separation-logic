From stdpp Require Export namespaces.
From gpfsl.lang Require Export notation.
From gpfsl.base_logic Require Import vprop.
From gpfsl.logic Require Import lifting.
From gpfsl.examples.smr Require Export common rcu.base_spec.

From iris.prelude Require Import options.
Set Printing Projections.

Definition lhview : Type := gmap aid nat.

Record rcutype {Σ} `{noprolG Σ} : Type := {
  rty_ty :> type Σ;
  (** Seen [n]th event in [a]'s link history. *)
  rty_linked : ∀ (a : aid) (n : nat), vProp Σ;
  rty_linked_persistent : ∀ a n, Persistent (rty_linked a n);
}.
Global Arguments rcutype : clear implicits.
Global Arguments rcutype _ {_} : assert.
Global Existing Instances rty_linked_persistent.

Definition RcuBlockInfoT Σ `{noprolG Σ} (N : namespace) : Type :=
  ∀ (γd : gname) (l : loc) (a : aid) (rty : rcutype Σ), vProp Σ.

(**
  [lV]: View on link histories. Each block has history of its successors ([list (option aid)]).
  [lV] represents how much of the link history the guard has observed.
*)
Definition GuardT Σ (N : namespace) : Type :=
  ∀ (γd : gname) (γg : gname) (g : loc) (lV : lhview), vProp Σ.

Definition GuardedBlockInfoT Σ `{noprolG Σ} (N : namespace) : Type :=
  ∀ (γd : gname) (γg : gname) (l : loc) (a : aid) (rty : rcutype Σ), vProp Σ.

(** Ownership of the link history of [a]. *)
(* For now we only support single outgoing edge from each node.
But it is straightforward to support multiple outgoing edges. *)
Definition RcuPointsToT Σ (N : namespace) : Type :=
  ∀ (γd : gname) (a : aid) (Ha : list (option aid)), vProp Σ.

(* Persistent snapshot of RcuPointsTo at each index *)
Definition RcuPointsToSnapT Σ (N : namespace) : Type :=
  ∀ (γd : gname) (a : aid) (n : nat) (next : option aid), vProp Σ.

(** The ownership of the incoming edges to `a`. *)
Definition RcuPointedByT Σ : Type :=
  ∀ (γd : gname) (a : aid) (B : gset (aid * nat)), vProp Σ.

Section traversal_spec.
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
  (RcuDomain : DomainT Σ N)
  (RcuBlockInfo : RcuBlockInfoT Σ N)
  (RetirePerm : RetirePermT Σ)
  (Inactive : InactiveT Σ)
  (Guard : GuardT Σ N)
  (GuardedBlockInfo : GuardedBlockInfoT Σ N)
  (RcuPointsTo : RcuPointsToT Σ N)
  (RcuPointsToSnap : RcuPointsToSnapT Σ N)
  (RcuPointedBy : RcuPointedByT Σ)
  .

Definition rcu_domain_new_spec' : Prop :=
  ∀ tid,
  {{{ True }}}
    rcu_domain_new [] @ tid; ⊤
  {{{ (γd : gname) d, RET #d; RcuDomain γd d }}}.

Definition RcuDomain_register' : Prop :=
  ∀ (rty : rcutype Σ) (A : gset aid) (Rest : aid → vProp Σ) l E E' γd d,
  E' ## ↑N →
  ↑N ⊆ E →
  E' ⊆ E →
  RcuDomain γd d -∗
  ⎡ †l…(rty.(ty_size)) ⎤ -∗
  (* Note: Assumes ty_res doesn't contain RcuPointsTo. See the SC version if that's necessary. *)
  (∀ a, ⌜a ∉ A⌝ ={E'}=∗ rty.(ty_res) l a ∗ Rest a)
  ={E}=∗
  ∃ a, ⌜a ∉ A⌝ ∗
    RcuBlockInfo γd l a rty ∗
    RcuPointsTo γd a [] ∗
    RcuPointedBy γd a ∅ ∗
    Rest a.

Definition guard_new_spec' : Prop :=
  ∀ γd d tid,
  RcuDomain γd d -∗
  {{{ True }}}
    guard_new [ #d] @ tid; ⊤
  {{{ (g : loc), RET #g; Inactive γd g }}}.

Definition guard_activate_spec' : Prop :=
  ∀ γd d g tid,
  RcuDomain γd d -∗
  {{{ Inactive γd g }}}
    guard_activate [ #g] @ tid; ⊤
  {{{ γg lV, RET #☠; Guard γd γg g lV }}}.

(** Guard protects blocks that are not detached yet. *)
Definition Guard_protect_RcuPointedBy' : Prop :=
  ∀ E γd d l a rty γg g lV B V,
  ↑N ⊆ E →
  RcuDomain γd d -∗
  Guard γd γg g lV -∗
  RcuBlockInfo γd l a rty -∗
  @{V} RcuPointedBy γd a B
  ={E}=∗
  Guard γd γg g lV ∗
  @{V} RcuPointedBy γd a B ∗
  GuardedBlockInfo γd γg l a rty.

Definition RcuPointsToSnap_get' : Prop :=
  ∀ i next γd a Ha,
  Ha !! i = Some next →
  RcuPointsTo γd a Ha -∗
  RcuPointsToSnap γd a i next.

(** Guard protects blocks that can be reached by traversal. *)
Definition Guard_protect_RcuPointsTo' : Prop :=
  ∀ i E γd d l1 l2 a1 a2 rty1 rty2 γg g lV,
  ↑N ⊆ E →
  (* with the guard's observation [lV] (taken from [Guard_seen_lhview']) *)
  lV !! a1 ⊑ Some i →
  RcuDomain γd d -∗
  Guard γd γg g lV -∗
  GuardedBlockInfo γd γg l1 a1 rty1 -∗
  (* The user read [a2] from [a1] *)
  RcuPointsToSnap γd a1 i (Some a2) -∗
  RcuBlockInfo γd l2 a2 rty2
  ={E}=∗
  Guard γd γg g lV ∗
  GuardedBlockInfo γd γg l2 a2 rty2.

Definition Guard_seen_linked' : Prop :=
  ∀ a n E γd γg g lV l rty V,
  ↑N ⊆ E →
  lV !! a = Some n →
  Guard γd γg g lV -∗
  @{V} RcuBlockInfo γd l a rty
  ={E}=∗
  Guard γd γg g lV ∗
  ▷ rty.(rty_linked) a n.

Definition Guard_acc' : Prop :=
  ∀ rty E γd γg g lV l a,
  ↑N ⊆ E →
  GuardedBlockInfo γd γg l a rty -∗
  Guard γd γg g lV ={E,E∖↑N}=∗
  ∃ V, ⊔{V} ▷ rty.(ty_res) l a ∗
      (⊔{V} ▷ rty.(ty_res) l a ={E∖↑N,E}=∗ Guard γd γg g lV).

Definition guard_deactivate_spec' : Prop :=
  ∀ γd d γg g lV tid,
  RcuDomain γd d -∗
  {{{ Guard γd γg g lV }}}
    guard_deactivate [ #g] @ tid; ⊤
  {{{ RET #☠; Inactive γd g }}}.

Definition guard_drop_spec' : Prop :=
  ∀ γd d γg g lV tid,
  RcuDomain γd d -∗
  {{{ Guard γd γg g lV }}}
    guard_drop [ #g] @ tid; ⊤
  {{{ RET #☠; True }}}.

Definition guard_drop_inactive_spec' : Prop :=
  ∀ γd d g tid,
  RcuDomain γd d -∗
  {{{ Inactive γd g }}}
    guard_drop [ #g] @ tid; ⊤
  {{{ RET #☠; True }}}.

Definition RetirePerm_Guard_agree' : Prop :=
  ∀ γd γg g l lV a1 a2 rty1 rty2,
  RetirePerm γd a1 -∗ RcuBlockInfo γd l a1 rty1 -∗
  Guard γd γg g lV -∗ GuardedBlockInfo γd γg l a2 rty2 -∗
  ⌜ a1 = a2 ⌝.

Definition GuardedBlockInfo_agree' : Prop :=
  ∀ γd γg l a1 a2 rty1 rty2,
  GuardedBlockInfo γd γg l a1 rty1 -∗
  GuardedBlockInfo γd γg l a2 rty2 -∗
  ⌜ a1 = a2 ⌝.

Definition RcuPointsTo_link' : Prop :=
  ∀ γd a1 Ha1 a2 B2,
  RcuPointsTo γd a1 Ha1 -∗
  RcuPointedBy γd a2 B2
  ==∗
  RcuPointsTo γd a1 (Ha1 ++ [Some a2]) ∗
  RcuPointedBy γd a2 (B2 ∪ {[ (a1, length Ha1) ]}).

Definition RcuPointsTo_unlink' : Prop :=
  ∀ E γd l1 a1 rty1 Ha1 a2 B2 V,
  ↑N ⊆ E →
  last Ha1 = Some (Some a2) →
  @{V} RcuBlockInfo γd l1 a1 rty1 -∗
  RcuPointsTo γd a1 Ha1 -∗
  RcuPointedBy γd a2 B2 -∗
  rty1.(rty_linked) a1 (length Ha1)
  ={E}=∗
  RcuPointsTo γd a1 (Ha1 ++ [None]) ∗
  RcuPointedBy γd a2 (B2 ∖ {[ (a1, length Ha1 - 1) ]}).

Definition RcuPointsTo_update' : Prop :=
  ∀ E γd l1 a1 rty1 Ha1 a2 B2 a3 B3 V,
  ↑N ⊆ E →
  last Ha1 = Some (Some a2) →
  @{V} RcuBlockInfo γd l1 a1 rty1 -∗
  RcuPointsTo γd a1 Ha1 -∗
  RcuPointedBy γd a2 B2 -∗
  RcuPointedBy γd a3 B3 -∗
  rty1.(rty_linked) a1 (length Ha1)
  ={E}=∗
  RcuPointsTo γd a1 (Ha1 ++ [Some a3]) ∗
  RcuPointedBy γd a2 (B2 ∖ {[ (a1, length Ha1 - 1) ]}) ∗
  RcuPointedBy γd a3 (B3 ∪ {[ (a1, length Ha1) ]}).

Definition RcuPointsTo_mark' : Prop :=
  ∀ E γd l1 a1 rty1 Ha1 a2 B2 V,
  ↑N ⊆ E →
  last Ha1 = Some (Some a2) →
  @{V} RcuBlockInfo γd l1 a1 rty1 -∗
  RcuPointsTo γd a1 Ha1 -∗
  RcuPointedBy γd a2 B2 -∗
  rty1.(rty_linked) a1 (length Ha1)
  ={E}=∗
  RcuPointsTo γd a1 (Ha1 ++ [Some a2]) ∗
  RcuPointedBy γd a2 (B2 ∖ {[ (a1, length Ha1 - 1) ]} ∪ {[ (a1, length Ha1) ]}).

(** Delayed cleanup of predecessor set using over-approximating predecessor set. *)
Definition RcuPointedBy_detach' : Prop :=
  ∀ γd a,
  RcuPointedBy γd a ∅
  ==∗
  RetirePerm γd a.

Definition RcuPointedBy_clean' : Prop :=
  ∀ n γd a1 a2 B,
  RetirePerm γd a1 -∗
  RcuPointedBy γd a2 B -∗
  RetirePerm γd a1 ∗
  RcuPointedBy γd a2 (B ∖ {[ (a1, n) ]}).

Definition RcuPointedBy_seen_next' : Prop :=
  ∀ n n' E γd l1 a1 rty1 a2 B2 V,
  ↑N ⊆ E →
  n < n' →
  @{V} RcuBlockInfo γd l1 a1 rty1 -∗
  RcuPointedBy γd a2 B2 -∗
  rty1.(rty_linked) a1 n'
  ={E}=∗
  RcuPointedBy γd a2 (B2 ∖ {[ (a1, n) ]}).

Definition rcu_domain_retire_spec' : Prop :=
  ∀ sz γd d l a (rty : rcutype Σ) tid,
  sz = rty.(ty_size) →
  RcuDomain γd d -∗
  RcuBlockInfo γd l a rty -∗
  {{{ RetirePerm γd a }}}
    rcu_domain_retire [ #d; #l; #sz] @ tid; ⊤
  {{{ RET #☠; True }}}.

End traversal_spec.

Record rcu_traversal_spec {Σ} `{!noprolG Σ} {N : namespace} : Type := RcuTraversalSpec
{
  rcu_spec_code :> rcu_code;

  RcuDomain : DomainT Σ N;
  RcuBlockInfo : RcuBlockInfoT Σ N;
  RetirePerm : RetirePermT Σ;
  Inactive : InactiveT Σ;
  Guard : GuardT Σ N;
  GuardedBlockInfo : GuardedBlockInfoT Σ N;
  RcuPointsTo : RcuPointsToT Σ N;
  RcuPointsToSnap : RcuPointsToSnapT Σ N;
  RcuPointedBy : RcuPointedByT Σ;

  RcuDomain_Persistent : ∀ γd d, Persistent (RcuDomain γd d);
  RcuBlockInfo_Persistent : ∀ γd l a ty, Persistent (RcuBlockInfo γd l a ty);
  RetirePerm_Timeless : ∀ γd a, Timeless (RetirePerm γd a);
  GuardedBlockInfo_Persistent : ∀ γd γg l a ty, Persistent (GuardedBlockInfo γd γg l a ty);
  RcuPointsTo_Objective : ∀ γd a Ha, Objective (RcuPointsTo γd a Ha);
  RcuPointsTo_Timeless : ∀ γd a Ha, Timeless (RcuPointsTo γd a Ha);
  RcuPointsToSnap_Persistent : ∀ γd a n next, Persistent (RcuPointsToSnap γd a n next);
  RcuPointsToSnap_Objective : ∀ γd a n next, Objective (RcuPointsToSnap γd a n next);
  RcuPointsToSnap_Timeless : ∀ γd a n next, Timeless (RcuPointsToSnap γd a n next);
  RcuPointedBy_Timeless : ∀ γd a B, Timeless (RcuPointedBy γd a B);

  rcu_domain_new_spec : rcu_domain_new_spec' N rcu_spec_code.(rcu_domain_new) RcuDomain;
  RcuDomain_register : RcuDomain_register' N RcuDomain RcuBlockInfo RcuPointsTo RcuPointedBy;
  guard_new_spec : guard_new_spec' N rcu_spec_code.(guard_new) RcuDomain Inactive;
  guard_activate_spec : guard_activate_spec' N rcu_spec_code.(guard_activate) RcuDomain Inactive Guard;
  Guard_protect_RcuPointedBy : Guard_protect_RcuPointedBy' N RcuDomain RcuBlockInfo Guard GuardedBlockInfo RcuPointedBy;
  Guard_seen_linked : Guard_seen_linked' N RcuBlockInfo Guard;
  RcuPointsToSnap_get : RcuPointsToSnap_get' N RcuPointsTo RcuPointsToSnap;
  Guard_protect_RcuPointsTo : Guard_protect_RcuPointsTo' N RcuDomain RcuBlockInfo Guard GuardedBlockInfo RcuPointsToSnap;
  Guard_acc : Guard_acc' N Guard GuardedBlockInfo;
  guard_deactivate_spec : guard_deactivate_spec' N rcu_spec_code.(guard_deactivate) RcuDomain Inactive Guard;
  guard_drop_spec : guard_drop_spec' N rcu_spec_code.(guard_drop) RcuDomain Guard;
  guard_drop_inactive_spec : guard_drop_inactive_spec' N rcu_spec_code.(guard_drop) RcuDomain Inactive;
  RetirePerm_Guard_agree : RetirePerm_Guard_agree' N RcuBlockInfo RetirePerm Guard GuardedBlockInfo;
  GuardedBlockInfo_agree : GuardedBlockInfo_agree' N GuardedBlockInfo;
  RcuPointsTo_link : RcuPointsTo_link' N RcuPointsTo RcuPointedBy;
  RcuPointsTo_unlink : RcuPointsTo_unlink' N RcuBlockInfo RcuPointsTo RcuPointedBy;
  RcuPointsTo_update : RcuPointsTo_update' N RcuBlockInfo RcuPointsTo RcuPointedBy;
  RcuPointsTo_mark : RcuPointsTo_mark' N RcuBlockInfo RcuPointsTo RcuPointedBy;
  RcuPointedBy_detach : RcuPointedBy_detach' RetirePerm RcuPointedBy;
  RcuPointedBy_clean : RcuPointedBy_clean' RetirePerm RcuPointedBy;
  RcuPointedBy_seen_next : RcuPointedBy_seen_next' N RcuBlockInfo RcuPointedBy;
  rcu_domain_retire_spec : rcu_domain_retire_spec' N rcu_spec_code.(rcu_domain_retire) RcuDomain RcuBlockInfo RetirePerm;
}.

Global Arguments rcu_traversal_spec _ {_} _ : assert.
Global Existing Instances
  RcuDomain_Persistent
  RcuBlockInfo_Persistent
  RetirePerm_Timeless
  GuardedBlockInfo_Persistent
  RcuPointsTo_Objective
  RcuPointsTo_Timeless
  RcuPointsToSnap_Persistent
  RcuPointsToSnap_Objective
  RcuPointsToSnap_Timeless
  RcuPointedBy_Timeless
  .

Section helpers.
Context {Σ} `{!noprolG Σ} {N : namespace}
        {rcu : rcu_traversal_spec Σ N}.

Global Instance into_inv_guard γd γg l a ty : IntoInv (rcu.(GuardedBlockInfo) γd γg l a ty) N := {}.

Global Instance into_acc_guard E γd γg g lV l a ty :
  IntoAcc (rcu.(GuardedBlockInfo) γd γg l a ty) (↑N ⊆ E) (rcu.(Guard) γd γg g lV)%I
          (fupd E (E∖↑N)) (fupd (E∖↑N) E)
          (λ V, ⊔{V} ▷ ty.(ty_res) l a)%I
          (λ V, ⊔{V} ▷ ty.(ty_res) l a)%I (λ _, Some (rcu.(Guard) γd γg g lV))%I.
Proof.
  rewrite /IntoAcc /accessor. iIntros (?) "#Info_p G".
  iMod (rcu.(Guard_acc) with "Info_p G") as (V) "[R CloseG]"; [solve_ndisj|].
  iExists V. iFrame. iModIntro. done.
Qed.

End helpers.
