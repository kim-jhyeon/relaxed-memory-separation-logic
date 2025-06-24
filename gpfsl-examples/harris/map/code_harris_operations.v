From gpfsl.lang Require Export notation.
From gpfsl.logic Require Import repeat_loop new_delete atomic_exchange.

Notation null := (None &ₜ 0) (only parsing).

(* Node info *)
Notation nodeSize := 3 (only parsing).
Notation next := 0 (only parsing). (* tagged pointer to the next node *)
Notation key := 1 (only parsing). (* key value *)
Notation data := 2 (only parsing). (* data associated to the key *)

(* Cursor info *)
Notation cursorSize := 2 (only parsing).
Notation prev := 0 (only parsing).
Notation curr := 1 (only parsing).

Section harris_operations.

(** For simplicity of the proof, we always have two sentinel nodes:
    one for minimal node and the other for maximal node.
    User must call `lookup`, `insert`, `delete` for `key` strictly between `m` and `M`. *)
Definition harris_new : val :=
  λ: ["m"; "M"],
    let: "head" := new [ #nodeSize] in
    let: "tail" := new [ #nodeSize] in
    "head" +ₗ #next <- "tail";;
    "tail" +ₗ #next <- #null;;
    "head" +ₗ #key <- "m";;
    "tail" +ₗ #key <- "M";;
    (* Just store arbitrary data to the data field for proof simplicity *)
    "head" +ₗ #data <- #1;;
    "tail" +ₗ #data <- #1;;
    "head".

Definition harris_lookup (harris_find : val) : val :=
  λ: ["list"; "key"],
    let: "cursor" := new [ #cursorSize] in
    "cursor" +ₗ #prev <- "list";;
    "cursor" +ₗ #curr <- !ᵃᶜ("list" +ₗ #next);;
    let: "result" := harris_find ["cursor"; "key"] in
    let: "curr" := !("cursor" +ₗ #curr) in
    new_delete.delete [ #cursorSize; "cursor"];;
    if: "result"
    then !("curr" +ₗ #data) (* Return data of the node if key is found *)
    else #0.

Definition harris_insert (harris_find : val) : val :=
  rec: "loop" ["list"; "key"; "data"] :=
    let: "cursor" := new [ #cursorSize] in
    "cursor" +ₗ #prev <- "list";;
    "cursor" +ₗ #curr <- !ᵃᶜ("list" +ₗ #next);;
    let: "result" := harris_find ["cursor"; "key"] in
    let: "prev" := !("cursor" +ₗ #prev) in
    let: "curr" := !("cursor" +ₗ #curr) in
    new_delete.delete [ #cursorSize; "cursor"];;
    if: "result"
    then #false (* `key` already exists in the harris list, thus insertion fail *)
    else
      let: "node" := new [ #nodeSize] in
      "node" +ₗ #next <- "curr";;
      "node" +ₗ #key <- "key";;
      "node" +ₗ #data <- "data";;
      if: casʳᵃ("prev", "curr", "node")
      then #true
      else
        new_delete.delete [ #nodeSize; "node"];;
        "loop" ["list"; "key"; "data"].

Definition harris_delete (harris_find : val) : val :=
  rec: "loop" ["list"; "key"] :=
    let: "cursor" := new [ #cursorSize] in
    "cursor" +ₗ #prev <- "list";;
    "cursor" +ₗ #curr <- !ᵃᶜ("list" +ₗ #next);;
    let: "result" := harris_find ["cursor"; "key"] in
    let: "prev" := !("cursor" +ₗ #prev) in
    let: "curr" := !("cursor" +ₗ #curr) in
    new_delete.delete [ #cursorSize; "cursor"];;
    if: "result"
    then
      (* Found `key` from the list. *)
      let: "next" := !ʳˡˣ("curr" +ₗ #next) in
      if: (tag "next") = #0
      then
        if: casʳᵃ("curr" +ₗ #next, "next", ("next" `tag` #1)) (* Try logical deletion *)
        then
          casʳᵉˡ("prev" +ₗ #next, "curr", "next");; (* Physical deletion *)
          (* Return the data value of the deleted node *)
          !("curr" +ₗ #data)
        else "loop" ["list"; "key"]
      else (* `curr` is already logically deleted. Try again *)
        "loop" ["list"; "key"]
    else #0. (* couldn't find `key` from the list *)

End harris_operations.
