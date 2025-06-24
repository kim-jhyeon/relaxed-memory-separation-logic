From gpfsl.lang Require Export notation.
From gpfsl.logic Require Import repeat_loop new_delete atomic_exchange.

(* Node info *)
Notation nodeSize := 3 (only parsing).
Notation next := 0 (only parsing). (* tagged pointer to the next node *)
Notation key := 1 (only parsing). (* key value *)
Notation data := 2 (only parsing). (* data associated to the key *)

(* Information of cursor internally used in `harris_find` and `harris_find_inner` *)
Notation intCursorSize := 4 (only parsing).
Notation prev := 0 (only parsing).
Notation curr := 1 (only parsing).
Notation prev_next := 2 (only parsing).
Notation found := 3 (only parsing).

Section harris_find.

Definition harris_find_inner : val :=
  rec: "loop" ["icursor"; "key"] :=
    (* Due to sentinel node, `curr_node` is never a null value *)
    let: "curr_node" := !("icursor" +ₗ #curr) in
    let: "next" := !ᵃᶜ("curr_node" +ₗ #next) in
    if: (tag "next") = #0
    then
      let: "node_key" := !("curr_node" +ₗ #key) in
      if: "node_key" < "key"
      then
        "icursor" +ₗ #curr <- "next";;
        "icursor" +ₗ #prev <- "curr_node" +ₗ #next;;
        "icursor" +ₗ #prev_next <- "next";;
        "loop" ["icursor"; "key"]
      else
        "icursor" +ₗ #found <- "node_key" = "key";;
        if: !("icursor" +ₗ #prev_next) = !("icursor" +ₗ #curr)
        then #true
        else
          if: casʳᵉˡ(!("icursor" +ₗ #prev), !("icursor" +ₗ #prev_next), !("icursor" +ₗ #curr))
          then #true
          else #false
    else
      "icursor" +ₗ #curr <- "next" `tag` #0;;
      "loop" ["icursor"; "key"].

Definition harris_find : val :=
  rec: "loop" ["cursor"; "key"] :=
    let: "icursor" := new [ #intCursorSize] in
    "icursor" +ₗ #prev <- !("cursor" +ₗ #prev);;
    "icursor" +ₗ #curr <- !("cursor" +ₗ #curr);;
    "icursor" +ₗ #prev_next <- !("cursor" +ₗ #curr);;
    if: harris_find_inner ["icursor"; "key"]
    then
      "cursor" +ₗ #prev <- !("icursor" +ₗ #prev);;
      "cursor" +ₗ #curr <- !("icursor" +ₗ #curr);;
      let: "found" := !("icursor" +ₗ #found) in
      new_delete.delete [ #intCursorSize; "icursor"];;
      "found"
    else
      new_delete.delete [ #intCursorSize; "icursor"];;
      "loop" ["cursor"; "key"].

End harris_find.
