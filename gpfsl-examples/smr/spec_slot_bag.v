From gpfsl.logic Require Import logatom.

From gpfsl.examples Require Import loc_helper.
From gpfsl.examples.smr Require Import notation code_slot_bag.

Definition SlotT Σ : Type :=
  ∀ (γ : gname) (slotBag slot : loc) (idx : nat) (vs : list (option loc * view)), vProp Σ.
  
Definition SeenSlotT Σ : Type :=
  ∀ (γ : gname) (slotBag slot : loc) (idx : nat) (svs : list (option loc * view)), vProp Σ.

Definition IsSlotBagT Σ : Type :=
  ∀ (γ : gname) (slotBag : loc), vProp Σ.

Definition SlotBagT Σ : Type :=
  ∀ (γ : gname) (slotBag : loc)
    (sbvmap : gmap loc (list (option loc * view)))
    (slist : list loc), vProp Σ.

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

Definition slot_bag_new_spec' : Prop :=
  ∀ tid,
  {{{ True }}}
    slot_bag_new [] @ tid; ⊤
  {{{ γ (slotBag : loc), RET #slotBag;
      IsSlotBag γ slotBag ∗
      SlotBag γ slotBag ∅ [] ∗
      SeenSlotList γ slotBag [] }}}.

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

Definition slot_set_spec' : Prop :=
  ∀ γ (slotBag slot : loc) (idx : nat) vs V (v: option loc) tid N (DISJN : N ## histN),
  ▷ Slot γ slotBag slot idx vs -∗ ⊒V -∗
  <<< ∀ sbvmap slist, ▷ SlotBag γ slotBag sbvmap slist >>>
    slot_set [ #slot; #(oloc_to_lit v) ] @ tid; ↑N
  <<< ⌜ slist !! idx = Some slot ∧
        sbvmap !! slot = Some vs ⌝ ∗
      let sbvmap' := <[slot := vs ++ [(v, V)]]> sbvmap in
      SlotBag γ slotBag sbvmap' slist ∗
      Slot γ slotBag slot idx (vs ++ [(v, V)]),
      RET #☠, emp >>>.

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

Definition slot_read_value_spec' : Prop :=
  ∀ γ sbvmap (slist : list loc) slotBag (slot : loc) idx svs tid E (Sub : ↑histN ⊆ E),
  {{{ SlotBag γ slotBag sbvmap slist ∗ SeenSlot γ slotBag slot idx svs }}}
    !ᵃᶜ #(slot >> slotValue) @ tid; E
  {{{ vs (n : nat) v V, RET #(oloc_to_lit v);
      ⌜ sbvmap !! slot = Some vs ∧
        vs !! n = Some (v, V) ∧
        length svs - 1 ≤ n ⌝ ∗
      SlotBag γ slotBag sbvmap slist ∗ ⊒V }}}.

Definition slot_read_next_spec' : Prop :=
  ∀ γ sbvmap (slist sslist : list loc) slotBag (slot : loc) idx tid E (Sub : ↑histN ⊆ E)
    (_ : sslist !! idx = Some slot),
  {{{ SlotBag γ slotBag sbvmap slist ∗ SeenSlotList γ slotBag sslist }}}
    ! #(slot >> slotNext) @ tid; E
  {{{ RET #(oloc_to_lit (last (take idx sslist)));
      SlotBag γ slotBag sbvmap slist }}}.

Definition Slot_SeenSlot' : Prop :=
  ∀ γ slotBag slot idx vs,
    Slot γ slotBag slot idx vs -∗ SeenSlot γ slotBag slot idx vs.

Definition SeenSlotList_SeenSlot' : Prop :=
  ∀ γ slotBag sslist idx slot,
    sslist !! idx = Some slot →
    SeenSlotList γ slotBag sslist -∗
    ∃ svs, SeenSlot γ slotBag slot idx svs.

Definition SlotBag_lookup' : Prop :=
  ∀ slotBag γ slot sbvmap slist idx vs,
    SlotBag γ slotBag sbvmap slist -∗ Slot γ slotBag slot idx vs -∗
    ⌜ slist !! idx = Some slot ∧
      sbvmap !! slot = Some vs ⌝.

Definition SlotBag_prefix' : Prop :=
  ∀ slotBag γ sbvmap slist sslist,
    SlotBag γ slotBag sbvmap slist -∗ SeenSlotList γ slotBag sslist -∗
    ⌜ sslist `prefix_of` slist ⌝.

Definition SlotBag_NoDup' : Prop :=
  ∀ slotBag γ sbvmap slist,
    SlotBag γ slotBag sbvmap slist -∗ ⌜NoDup slist⌝.

Definition SlotBag_SeenSlot' : Prop :=
  ∀ γ sbvmap slist slotBag slot idx svs,
    SlotBag γ slotBag sbvmap slist -∗
    SeenSlot γ slotBag slot idx svs -∗
    ⌜ slist !! idx = Some slot ∧ (∃ vs, sbvmap !! slot = Some vs ∧ svs `prefix_of` vs) ⌝.

Definition SeenSlot_valid' : Prop :=
  ∀ γ slotBag slot slot' idx svs svs',
    SeenSlot γ slotBag slot idx svs -∗
    SeenSlot γ slotBag slot' idx svs' -∗
    ⌜ slot = slot' ∧ (svs `prefix_of` svs' ∨ svs' `prefix_of` svs) ⌝.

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
