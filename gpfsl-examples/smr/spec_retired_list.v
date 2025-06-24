From gpfsl.logic Require Import logatom.

From gpfsl.examples Require Import loc_helper.
From gpfsl.examples.smr Require Import notation code_retired_list.

(* The followings define types of the four predicates used in this specification:
   `Slot`, `SeenSlot`, `IsSlotBag`, `SlotBag`, and `SeenSlotList` *)

(* `RetiredNode` asserts the content stored in an internal node used in the retired list data structure.

   Paramters:
   - rNode: The memory location of this internal node
   - r: The memory location of a retired node
   - next: The memory location of next node in the retired list structure
   - size: The size of the memory block of `r`
   - epoch: The epoch number at which the node `r` got retired
*)
Definition RetiredNodeT Σ : Type :=
  ∀ (rNode : loc) (r : loc) (next : option loc) (size: nat) (epoch: nat), vProp Σ.

(* `IsRetiredList` asserts an observation of the initialization of the retired
   list data structure. This is required to execute many operations on the
   retired list.

   Paramters:
   - γ: The unique identifier to the retired list object
   - rList: Memory location of the retired list
*)
Definition IsRetiredListT Σ : Type :=
  ∀ (γ: gname) (rList : loc), vProp Σ.

(* `RetiredList` asserts a collection of all retired nodes registered in this retired list structure.

   Paramters:
   - γ: The unique identifier to the retired list object
   - rList: Memory location of the retired list
   - rs: The list of retired nodes. Each entry of `rs` is a tuple of `r`, `size,` and
         `epoch` paramters in the `RetiredNode` predicate
*)
Definition RetiredListT Σ : Type :=
  ∀ (γ: gname) (rList : loc) (rs : list (loc * nat * nat)), vProp Σ.

(* `RetiredNodes` is a collection of `RetiredNode` resources.
   See `retired_nodes_cons` rule for more information. *)
Definition RetiredNodesT Σ : Type :=
  ∀ (rNode : option loc) (rs : list (loc * nat * nat)), vProp Σ.

Section spec.
Context {Σ} `{!noprolG Σ}.
Context
  (RetiredNode : RetiredNodeT Σ)
  (IsRetiredList : IsRetiredListT Σ)
  (RetiredList : RetiredListT Σ)
  (RetiredNodes : RetiredNodesT Σ).

(* When the information of retired node (at `ptr`) is given,
   this function creates a new internal node to be later inserted into the retired list.  *)
Definition retired_node_new_spec' : Prop :=
  ∀ ptr size epoch tid,
  {{{ True }}}
    retired_node_new [ #ptr; #size; #epoch ] @ tid; ⊤
  {{{ rNode, RET #rNode; RetiredNode rNode ptr None size epoch }}}.

(* Returns the next node of the given internal node in the retired list *)
Definition retired_node_next_spec' : Prop :=
  ∀ rNode r next size epoch tid,
  {{{ RetiredNode rNode r next size epoch }}}
    retired_node_next [ #rNode ] @ tid; ⊤
  {{{ RET #(oloc_to_lit next); RetiredNode rNode r next size epoch }}}.

(* Returns the memory location of the retired node stored in the given internal node *)
Definition retired_node_ptr_spec' : Prop :=
  ∀ rNode r next size epoch tid,
  {{{ RetiredNode rNode r next size epoch }}}
    retired_node_ptr [ #rNode ] @ tid; ⊤
  {{{ RET #r; RetiredNode rNode r next size epoch }}}.

(* Returns the size of retired node's memory block stored in the given internal node *)
Definition retired_node_size_spec' : Prop :=
  ∀ rNode r next size epoch tid,
  {{{ RetiredNode rNode r next size epoch }}}
    retired_node_size [ #rNode ] @ tid; ⊤
  {{{ RET #size; RetiredNode rNode r next size epoch }}}.

(* Returns the epoch number stored in the given internal node *)
Definition retired_node_epoch_spec' : Prop :=
  ∀ rNode r next size epoch tid,
  {{{ RetiredNode rNode r next size epoch }}}
    retired_node_epoch [ #rNode ] @ tid; ⊤
  {{{ RET #epoch; RetiredNode rNode r next size epoch }}}.

(* Deallocates the internal node *)
Definition retired_node_drop_spec' : Prop :=
  ∀ rNode r next size epoch tid,
  {{{ RetiredNode rNode r next size epoch }}}
    retired_node_drop [ #rNode ] @ tid; ⊤
  {{{ RET #☠; True }}}.

(* Creates a new retired list *)
Definition retired_list_new_spec' : Prop :=
  ∀ tid,
  {{{ True }}}
    retired_list_new [] @ tid; ⊤
  {{{ rList, RET #rList; ∃ γ, IsRetiredList γ rList ∗ RetiredList γ rList [] }}}.

(* Insert the given internal node into the retired list *)
Definition retired_list_push_spec' : Prop :=
  ∀ γ rNode r next size epoch (rList : loc) tid N,
  RetiredNode rNode r next size epoch -∗
  IsRetiredList γ rList -∗
  <<< ∀ rs, ▷ RetiredList γ rList rs >>>
    retired_list_push [ #rList; #rNode ] @ tid; ↑N
  <<< RetiredList γ rList ((r, size, epoch) :: rs), RET #☠, emp >>>.

(* Pop out the entire list of retired nodes from the retired list *)
Definition retired_list_pop_all_spec' : Prop :=
  ∀ γ (rList : loc) tid N,
  IsRetiredList γ rList -∗
  <<< ∀ rs, ▷ RetiredList γ rList rs >>>
    retired_list_pop_all [ #rList ] @ tid; ↑N
  <<< ∃ (rNode : option loc),
        RetiredList γ rList [] ∗ RetiredNodes rNode rs,
      RET #(oloc_to_lit rNode), emp >>>.

(* Relation between `RetiredNodes` and `RetiredNode`:
   `RetiredNodes` is a collection of `RetiredNode` *)
Definition retired_nodes_cons' : Prop :=
  ∀ rNode rs,
  RetiredNodes (Some rNode) rs ⊣⊢
  ∃ r rs' next size epoch, ⌜rs = (r, size, epoch) :: rs'⌝ ∗
    RetiredNode rNode r next size epoch ∗ RetiredNodes next rs'.

End spec.

Record retired_list_spec {Σ} `{!noprolG Σ} : Type := RetiredSetSpec {
  RetiredNode : RetiredNodeT Σ;
  IsRetiredList : IsRetiredListT Σ;
  RetiredList : RetiredListT Σ;
  RetiredNodes : RetiredNodesT Σ;

  RetiredNode_Timeless : ∀ rNode ptr next size epoch, Timeless (RetiredNode rNode ptr next size epoch);
  IsRetiredList_Timeless : ∀ γ rList, Timeless (IsRetiredList γ rList);
  IsRetiredList_Persistent : ∀ γ rList, Persistent (IsRetiredList γ rList);
  RetiredList_Timeless : ∀ γ rList rs, Timeless (RetiredList γ rList rs);
  RetiredNodes_Timeless : ∀ rNode rs, Timeless (RetiredNodes rNode rs);

  RetiredList_Objective : ∀ γ rList rs, Objective (RetiredList γ rList rs);

  retired_nodes_cons : retired_nodes_cons' RetiredNode RetiredNodes;
  retired_node_new_spec : retired_node_new_spec' RetiredNode;
  retired_node_next_spec : retired_node_next_spec' RetiredNode;
  retired_node_ptr_spec : retired_node_ptr_spec' RetiredNode;
  retired_node_size_spec : retired_node_size_spec' RetiredNode;
  retired_node_epoch_spec : retired_node_epoch_spec' RetiredNode;
  retired_node_drop_spec : retired_node_drop_spec' RetiredNode;
  retired_list_new_spec : retired_list_new_spec' IsRetiredList RetiredList;
  retired_list_push_spec : retired_list_push_spec' RetiredNode IsRetiredList RetiredList;
  retired_list_pop_all_spec : retired_list_pop_all_spec' IsRetiredList RetiredList RetiredNodes;
}.

Global Arguments retired_list_spec _ {_}.
Global Existing Instances RetiredNode_Timeless IsRetiredList_Timeless IsRetiredList_Persistent RetiredList_Timeless RetiredNodes_Timeless RetiredList_Objective.
