From gpfsl.logic Require Import logatom.

From gpfsl.examples Require Import loc_helper.
From gpfsl.examples.smr Require Import notation code_slot_bag_onat.

Definition onat_to_lit (nopt : option nat) : lit :=
  match nopt with
  | None   => LitInt (-1)
  | Some n => LitInt n
  end.

Global Instance onat_to_lit_inj : Inj (=) (=) onat_to_lit.
Proof.
  intros [] []; simpl; try naive_solver.
  all: inversion 1; lia.
Qed.

(* The followings define types of the five predicates used in this specification:
   `Slot`, `SeenSlot`, `IsSlotBag`, `SlotBag`, and `SeenSlotList` *)

(* `Slot` is a single-writer permission to write to the `idx`th slot.

   Parameters:
   - γ: The unique identifier to the slot bag object
   - slotBag: Memory location of the slot bag object
   - slot: Memory location of this particular slot
   - idx: The index of this slot among all slots
   - vs: History of values stored in this slot.
         Each element in `vs` is a pair consisting of an optional natural number (i.e.,
         a local epoch for the corresponding guard) and the thread view of the thread
         that wrote the value to this slot. *)
Definition SlotT Σ : Type :=
  ∀ (γ : gname) (slotBag slot : loc) (idx : nat) (vs : list (option nat * view)), vProp Σ.

(* `SeenSlot` is a persistent resource that records an observation of memory
   writes to the `idx`th slot. Due to the memory's causality guarantees, this
   resource ensures that the current thread will read a value written at a
   timestamp no earlier than any of the values in the observed set `svs`.

   Parameters:
   - γ: The unique identifier to the slot bag object
   - slotBag: Memory location of the slot bag object
   - slot: Memory location of this particular slot
   - idx: The index of this slot among all slots
   - svs: A snapshot of the history of values in the `Slot` resource.
          This means current thread has observed all memory writes in `svs` *)
Definition SeenSlotT Σ : Type :=
  ∀ (γ : gname) (slotBag slot : loc) (idx : nat) (svs : list (option nat * view)), vProp Σ.

(* `IsSlotBag` is a persistent resource that asserts an observation of
   initialization of the slot bag. This observation is the minimal requirement
   to access the slot bag and get the head of the list of slots by the
   `slot_bag_read_head_spec` rule.

   Parameters:
   - γ: The unique identifier to the slot bag object
   - slotBag: Memory location of the slot bag object *)
Definition IsSlotBagT Σ : Type :=
  ∀ (γ : gname) (slotBag : loc), vProp Σ.

(* `SlotBag` is an ownership of current states of the slot bag.

   Parameters:
   - γ: The unique identifier to the slot bag object
   - slotBag: Memory location of the slot bag object
   - sbvmap: Map from each valid slot location to the current history of values stored in the slot
   - slist: The list of all slots in the slot bag *)
Definition SlotBagT Σ : Type :=
  ∀ (γ : gname) (slotBag : loc)
    (sbvmap : gmap loc (list (option nat * view)))
    (slist : list loc), vProp Σ.

(* `SeenSlotList` is a persistent resource that records an observation of the list
   of slots in the slot bag. Due to the memory's causality guarantees, this
   resource ensures that any list of slots read by the current thread will
   include the slots observed in this record.

   Parameters:
   - γ: The unique identifier to the slot bag object
   - slotBag: Memory location of the slot bag object
   - sslist: The list of slots in the slot bag that current thread has observed.
             This is always a sublist of the `slist` parameter in the `SlotBag` resource. *)
Definition SeenSlotListT Σ : Type :=
  ∀ (γ : gname) (slotBag : loc) (sslist : list loc), vProp Σ.

Section spec.
Context `{!noprolG Σ}.
Context
  (Slot : SlotT Σ)
  (IsSlotBag : IsSlotBagT Σ)
  (SlotBag : SlotBagT Σ)
  (SeenSlotList : SeenSlotListT Σ)
  (SeenSlot : SeenSlotT Σ)
  .

(* Creates a new slot bag object *)
Definition slot_bag_new_spec' : Prop :=
  ∀ tid,
  {{{ True }}}
    slot_bag_new [] @ tid; ⊤
  {{{ γ (slotBag : loc), RET #slotBag;
      IsSlotBag γ slotBag ∗
      SlotBag γ slotBag ∅ [] ∗
      SeenSlotList γ slotBag [] }}}.

(* Creates a new slot into the slot bag *)
Definition slot_bag_acquire_slot_spec' : Prop :=
  ∀ γ (slotBag : loc) V tid N (DISJN : N ## histN),
  IsSlotBag γ slotBag -∗ ⊒V -∗
  <<< ∀ sbvmap slist, ▷ SlotBag γ slotBag sbvmap slist >>>
    slot_bag_acquire_slot [ #slotBag ] @ tid; ↑N
  <<< ∃ slist' (slot : loc) (idx : nat),
        let sbvmap' := <[slot := [(None, V)]]> sbvmap in
        SlotBag γ slotBag sbvmap' slist' ∗
        Slot γ slotBag slot idx [(None, V)] ∗
        ⌜ slist' = slist ++ [slot]
        ∧ sbvmap !! slot = None
        ∧ idx = length slist ⌝,
      RET #slot, emp >>>.

(* Get a list of slots from the slot bag *)
Definition slot_bag_read_head_spec' : Prop :=
  ∀ (obs : option nat) γ slotBag sbvmap slist tid E (Sub : ↑histN ⊆ E),
  {{{ SlotBag γ slotBag sbvmap slist ∗
      (* Observation of initialization of slotbag *)
      IsSlotBag γ slotBag ∗
      (* (Optional) Observation of head messages.
        This operation should guarantee to read a value not older than this observation if given. *)
      match obs with
      | Some idx => ∃ slot vs, SeenSlot γ slotBag slot idx vs
      | None => emp
      end }}}
    !ᵃᶜ #(slotBag >> slotBagHead) @ tid; E
  {{{ sslist, RET #(oloc_to_lit (last sslist));
      ⌜ sslist `prefix_of` slist
      ∧ match obs with
        | Some idx => idx < length sslist
        | None => True
        end ⌝ ∗
      SlotBag γ slotBag sbvmap slist ∗
      SeenSlotList γ slotBag sslist }}}.

(* Write a value to the slot *)
Definition slot_set_spec' : Prop :=
  ∀ γ (slotBag slot : loc) (idx : nat) vs V (v: option nat) tid N (DISJN : N ## histN),
  ▷ Slot γ slotBag slot idx vs -∗ ⊒V -∗
  <<< ∀ sbvmap slist, ▷ SlotBag γ slotBag sbvmap slist >>>
    slot_set [ #slot; #(onat_to_lit v) ] @ tid; ↑N
  <<< ⌜ slist !! idx = Some slot ∧
        sbvmap !! slot = Some vs ⌝ ∗
      let sbvmap' := <[slot := vs ++ [(v, V)]]> sbvmap in
      SlotBag γ slotBag sbvmap' slist ∗
      Slot γ slotBag slot idx (vs ++ [(v, V)]),
      RET #☠, emp >>>.

(* Write `None` to the slot *)
Definition slot_unset_spec' : Prop :=
  ∀ γ (slotBag slot : loc) (idx : nat) vs V tid N (DISJN : N ## histN),
  ▷ Slot γ slotBag slot idx vs -∗ ⊒V -∗
  <<< ∀ sbvmap slist, ▷ SlotBag γ slotBag sbvmap slist >>>
    slot_unset [ #slot ] @ tid; ↑N
  <<< ⌜ slist !! idx = Some slot ∧
        sbvmap !! slot = Some vs ⌝ ∗
      let sbvmap' := <[slot := vs ++ [(None, V)]]> sbvmap in
      SlotBag γ slotBag sbvmap' slist ∗
      Slot γ slotBag slot idx (vs ++ [(None, V)]),
      RET #☠, emp >>>.

(* Read a value from the slot *)
Definition slot_read_value_spec' : Prop :=
  ∀ γ sbvmap (slist : list loc) slotBag (slot : loc) idx svs tid E (Sub : ↑histN ⊆ E),
  {{{ SlotBag γ slotBag sbvmap slist ∗ SeenSlot γ slotBag slot idx svs }}}
    !ᵃᶜ #(slot >> slotValue) @ tid; E
  {{{ vs (n : nat) v V, RET #(onat_to_lit v);
      ⌜ sbvmap !! slot = Some vs ∧
        vs !! n = Some (v, V) ∧
        length svs - 1 ≤ n ⌝ ∗
      SlotBag γ slotBag sbvmap slist ∗ ⊒V }}}.

(* Read the memory location of the next slot in the slot list *)
Definition slot_read_next_spec' : Prop :=
  ∀ γ sbvmap (slist sslist : list loc) slotBag (slot : loc) idx tid E (Sub : ↑histN ⊆ E)
      (_ : sslist !! idx = Some slot),
  {{{ SlotBag γ slotBag sbvmap slist ∗ SeenSlotList γ slotBag sslist }}}
    !ʳˡˣ #(slot >> slotNext) @ tid; E
  {{{ RET #(oloc_to_lit (last (take idx sslist)));
      SlotBag γ slotBag sbvmap slist }}}.

(* The single-writer permission `Slot` implies the full observation
   of memory writes to this slot *)
Definition Slot_SeenSlot' : Prop :=
  ∀ γ slotBag slot idx vs,
    Slot γ slotBag slot idx vs -∗ SeenSlot γ slotBag slot idx vs.

(* `SeenSlotList` includes the `SeenSlot` which is needed to read a value from the slot *)
Definition SeenSlotList_SeenSlot' : Prop :=
  ∀ γ slotBag sslist idx slot,
    sslist !! idx = Some slot →
    SeenSlotList γ slotBag sslist -∗
    ∃ svs, SeenSlot γ slotBag slot idx svs.

(* Current state of the the slot `slot` is also tracked in `SlotBag` resource *)
Definition SlotBag_lookup' : Prop :=
  ∀ slotBag γ slot sbvmap slist idx vs,
  SlotBag γ slotBag sbvmap slist -∗ Slot γ slotBag slot idx vs -∗
    ⌜ slist !! idx = Some slot ∧
      sbvmap !! slot = Some vs ⌝.

(* The `sslist` parameter in `SeenSlotList` is a persistent snapshot of `slist` in `SlotBag` *)
Definition SlotBag_prefix' : Prop :=
  ∀ slotBag γ sbvmap slist sslist,
  SlotBag γ slotBag sbvmap slist -∗ SeenSlotList γ slotBag sslist -∗
    ⌜ sslist `prefix_of` slist ⌝.

(* Memory location of each slot is distinct *)
Definition SlotBag_NoDup' : Prop :=
  ∀ slotBag γ sbvmap slist,
  SlotBag γ slotBag sbvmap slist -∗ ⌜NoDup slist⌝.

(* The `svs` parameter in `SeenSlot` is a valid snapshot of current state *)
Definition SlotBag_SeenSlot' : Prop :=
  ∀ γ sbvmap slist slotBag slot idx svs,
  SlotBag γ slotBag sbvmap slist -∗
  SeenSlot γ slotBag slot idx svs -∗
  ⌜ slist !! idx = Some slot ∧ (∃ vs, sbvmap !! slot = Some vs ∧ svs `prefix_of` vs) ⌝.

(* Relationship between two snapshots *)
Definition SeenSlot_valid' : Prop :=
  ∀ γ slotBag slot slot' idx svs svs',
    SeenSlot γ slotBag slot idx svs -∗
    SeenSlot γ slotBag slot' idx svs' -∗
    ⌜ slot = slot' ∧ (svs `prefix_of` svs' ∨ svs' `prefix_of` svs) ⌝.

(* Get a persistent snapshot of current state of the slot `slot` *)
Definition SlotBag_snap' : Prop :=
  ∀ idx slot vs γ slotBag sbvmap slist,
    slist !! idx = Some slot →
    sbvmap !! slot = Some vs →
    SlotBag γ slotBag sbvmap slist -∗
    ∃ Vb, @{Vb} SeenSlot γ slotBag slot idx vs.

End spec.

Record slot_bag_spec {Σ} `{!noprolG Σ} : Type := SlotBagSpec {
  Slot : SlotT Σ;
  SeenSlot : SeenSlotT Σ;
  IsSlotBag : IsSlotBagT Σ;
  SlotBag : SlotBagT Σ;
  SeenSlotList : SeenSlotListT Σ;

  Slot_Timeless : ∀ γ slotBag slot idx vs, Timeless (Slot γ slotBag slot idx vs);
  SeenSlot_Timeless : ∀ γ slotBag slot idx svs, Timeless (SeenSlot γ slotBag slot idx svs);
  SeenSlot_Persistent : ∀ γ slotBag slot idx svs, Persistent (SeenSlot γ slotBag slot idx svs);
  IsSlotBag_Timeless : ∀ γ slotBag, Timeless (IsSlotBag γ slotBag);
  IsSlotBag_Persistent : ∀ γ slotBag, Persistent (IsSlotBag γ slotBag);
  SlotBag_Timeless : ∀ γ slotBag sbvmap slist, Timeless (SlotBag γ slotBag sbvmap slist);
  SlotBag_Objective : ∀ γ slotBag sbvmap slist, Objective (SlotBag γ slotBag sbvmap slist);
  SeenSlotList_Persistent : ∀ γ slotBag sslist, Persistent (SeenSlotList γ slotBag sslist);

  slot_bag_new_spec : slot_bag_new_spec' IsSlotBag SlotBag SeenSlotList;
  slot_bag_acquire_slot_spec : slot_bag_acquire_slot_spec' Slot IsSlotBag SlotBag;
  slot_bag_read_head_spec : slot_bag_read_head_spec' IsSlotBag SlotBag SeenSlotList SeenSlot;
  slot_set_spec : slot_set_spec' Slot SlotBag;
  slot_unset_spec : slot_unset_spec' Slot SlotBag;
  slot_read_value_spec : slot_read_value_spec' SlotBag SeenSlot;
  slot_read_next_spec : slot_read_next_spec' SlotBag SeenSlotList;

  Slot_SeenSlot : Slot_SeenSlot' Slot SeenSlot;
  SeenSlotList_SeenSlot : SeenSlotList_SeenSlot' SeenSlotList SeenSlot;
  SlotBag_lookup : SlotBag_lookup' Slot SlotBag;
  SlotBag_prefix : SlotBag_prefix' SlotBag SeenSlotList;
  SlotBag_NoDup : SlotBag_NoDup' SlotBag;
  SlotBag_SeenSlot : SlotBag_SeenSlot' SlotBag SeenSlot;
  SeenSlot_valid : SeenSlot_valid' SeenSlot;
  SlotBag_snap : SlotBag_snap' SlotBag SeenSlot;
}.

Global Arguments slot_bag_spec _ {_}.
Global Existing Instances Slot_Timeless IsSlotBag_Timeless IsSlotBag_Persistent SlotBag_Timeless
  SlotBag_Objective SeenSlotList_Persistent SeenSlot_Persistent SeenSlot_Timeless.
