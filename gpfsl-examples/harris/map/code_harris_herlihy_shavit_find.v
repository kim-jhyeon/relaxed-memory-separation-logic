From gpfsl.lang Require Export notation.
From gpfsl.logic Require Import repeat_loop new_delete atomic_exchange.

(* Node info *)
Notation nodeSize := 3 (only parsing).
Notation next := 0 (only parsing). (* tagged pointer to the next node *)
Notation key := 1 (only parsing). (* key value *)
Notation data := 2 (only parsing). (* data associated to the key *)

(* Cursor info *)
Notation cursorSize := 2 (only parsing).
Notation prev := 0 (only parsing).
Notation curr := 1 (only parsing).

Section harris_herlihy_shavit_find.

Definition harris_herlihy_shavit_find : val :=
  rec: "loop" ["cursor"; "key"] :=
    let: "curr_node" := !("cursor" +ₗ #curr) in
    let: "curr_key" := !("curr_node" +ₗ #key) in
    if: "curr_key" < "key"
    then
      "cursor" +ₗ #prev <- "curr_node" +ₗ #next;;
      "cursor" +ₗ #curr <- !ᵃᶜ("curr_node" +ₗ #next) `tag` #0;;
      "loop" ["cursor"; "key"]
    else
      if: "curr_key" = "key"
      then
        (* This should be acquire ordering
           to guarantee rel-acq sync between delete -> lookup *)
        tag (!ᵃᶜ("curr_node" +ₗ #next)) = #0
      else
        #false.

End harris_herlihy_shavit_find.
