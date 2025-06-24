From gpfsl.lang Require Import notation.
From gpfsl.logic Require Import new_delete.

From gpfsl.examples.smr Require Import notation.

(** Sequential bag using linked list *)
Notation seqNodeSize := 2%nat (only parsing).
Notation seqNodeNext := 0%nat (only parsing).
Notation seqNodeValue := 1%nat (only parsing).
Notation seqSize := 1%nat (only parsing).
Notation seqHead := 0%nat (only parsing).

Definition seq_bag_new : val :=
  λ: [],
    let: "seq" := new [ #seqSize ] in
    "seq" +ₗ #seqHead <- #NULL;;
    "seq".

Definition seq_bag_add : val :=
  λ: ["seq"; "ptr"],
    let: "head" := !("seq" +ₗ #seqHead) in
    let: "seqNode" := new [ #seqNodeSize ] in
    "seqNode" +ₗ #seqNodeNext <- "head";;
    "seqNode" +ₗ #seqNodeValue <- "ptr";;
    "seq" +ₗ #seqHead <- "seqNode".

Definition seq_bag_contains_loop : val :=
  rec: "loop" ["head"; "ptr"] :=
    if: "head" = #NULL
    then #false
    else
      if: !("head" +ₗ #seqNodeValue) = "ptr"
      then #true
      else "loop" [!("head" +ₗ #seqNodeNext); "ptr"].

Definition seq_bag_contains : val :=
  λ: ["seq"; "ptr"],
    let: "head" := !("seq" +ₗ #seqHead) in
    seq_bag_contains_loop ["head"; "ptr"].

(** Slot *)
Notation slotSize := 2%nat (only parsing).
Notation slotNext := 0%nat (only parsing).
Notation slotValue := 1%nat (only parsing).

Definition slot_new : val :=
  λ: [],
    let: "slot" := new [ #slotSize ] in
    "slot" +ₗ #slotNext <- #NULL;;
    "slot" +ₗ #slotValue <- #NULL;;
    "slot".

Definition slot_set : val :=
  λ: ["slot"; "ptr"],
    "slot" +ₗ #slotValue <-ʳᵉˡ "ptr".

Definition slot_unset : val :=
  λ: ["slot"],
    "slot" +ₗ #slotValue <-ʳᵉˡ #NULL.

(** SlotBag *)
Notation slotBagSize := 1%nat (only parsing).
Notation slotBagHead := 0%nat (only parsing).

Definition slot_bag_new : val :=
  λ: [],
    let: "slotBag" := new [ #slotBagSize ] in
    "slotBag" +ₗ #slotBagHead <- #NULL;;
    "slotBag".

Definition slot_bag_push_slot_loop : val :=
  rec: "loop" ["slotBag"; "new"] :=
    let: "head" := !ʳˡˣ ("slotBag" +ₗ #slotBagHead) in
    "new" +ₗ #slotNext <- "head";;
    if: casʳᵉˡ("slotBag" +ₗ #slotBagHead, "head", "new") then
      #☠
    else
      "loop" ["slotBag"; "new"].

Definition slot_bag_acquire_slot : val :=
  λ: ["slotBag"],
      let: "new" := slot_new [] in
      slot_bag_push_slot_loop ["slotBag"; "new"];;
      "new".
