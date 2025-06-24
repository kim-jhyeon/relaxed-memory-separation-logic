From stdpp Require Export namespaces.
From iris.base_logic.lib Require Export iprop.
From gpfsl.lang Require Import notation.
From gpfsl.base_logic Require Import vprop na.
From iris.proofmode Require Import proofmode.
From iris.prelude Require Import options.

(** abstract, unique allocation id *)
Definition aid := positive.

(** Type of memory block
- [ty_res]: The resource of the memory block. This contains points-to.
  Once the client gets protection, they can access the block resource under view-join modality.
- [ty_unlinked]:
  Observation of the object's unlinking. This is DS-specific.
  For example in Harris's list, it's the observation of the first edge that
  shadows all the incoming edges and does not contain the node.
  For this to be useful, it should be timeless (but not required for proof of HP spec itself).
*)
Record type {Σ} `{noprolG Σ} : Type := {
  ty_size : nat;
  ty_res : ∀ (l : loc) (a : aid), vProp Σ;
  ty_res_na : ∀ l a E, ↑histN ⊆ E → ty_res l a ={E}=∗ ∃ vl, ⌜length vl = ty_size⌝ ∗ l ↦∗ vl;
  ty_unlinked : ∀ (l : loc) (a : aid), vProp Σ;
  ty_unlinked_persistent : ∀ l a, Persistent (ty_unlinked l a);
}.
Global Arguments type : clear implicits.
Global Arguments type _ {_} : assert.
Global Existing Instances ty_unlinked_persistent.

Definition DomainT Σ (N : namespace) : Type :=
  ∀ (γd : gname) (d : loc), vProp Σ.

Definition BlockInfoT Σ `{noprolG Σ} (N : namespace) : Type :=
  ∀ (γd : gname) (l : loc) (a : aid) (ty : type Σ), vProp Σ.

(** The permission to retire the object. Objective. *)
Definition RetirePermT Σ : Type :=
  ∀ (γd : gname) (a : aid), vProp Σ.

(** "Abstract" observation of the fact that the object unlinked, without
exposing the type. The protector combines this with [BlockInfo] to get actual
observation. See [SeenUnlinked_get']. This is necessary because we can't know
the type of [a] unfront. *)
Definition SeenUnlinkedT Σ : Type :=
  ∀ (γd : gname) (a : aid), vProp Σ.

(** subnamespace for management *)
Definition mgmtN (N : namespace) := N .@ "mgmt".
(** subnamespace for storing resources *)
Definition ptrsN (N : namespace) := N .@ "ptr".
Definition ptrN (N : namespace) (p : loc) := ptrsN N .@ p.

(* DS operations has implementation mask [↑dsN ∪ (ptrsN N)].
Teach [solve_ndisj] how to handle union + difference.  *)
Global Hint Extern 10 (_ ⊆ _ ∖ (_ ∪ _)) => rewrite <-(difference_difference_l_L (C:=coPset)) : ndisj.

Section common_spec.
Context `{!noprolG Σ} (N : namespace).

Variables
  (BlockInfo : BlockInfoT Σ N)
  (RetirePerm : RetirePermT Σ)
  (SeenUnlinked : SeenUnlinkedT Σ)
  .

(** The observation is returned under a later, because [SeenUnlinked] uses
saved prop. This is fine since [ty_unlinked] is likely to be timeless. The user
actually needs to strip yet another later attached to [BlockInfo], since
[BlockInfo] is in user's invariant and [BlockInfo] is not timeless. *)
(* NOTE: This can be avoided by using a fixed template for [ty_unlinked], which
limits the generality of the specification. *)
Definition SeenUnlinked_get' : Prop :=
  ∀ γd l a ty,
  SeenUnlinked γd a -∗
  BlockInfo γd l a ty -∗
  ▷ ty.(ty_unlinked) l a.

End common_spec.
