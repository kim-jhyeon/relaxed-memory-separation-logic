From gpfsl.lang Require Export notation.
From gpfsl.logic Require Import repeat_loop new_delete atomic_exchange.
From gpfsl.examples.smr Require Import rcu.base_spec.

Notation null := (None &ₜ 0) (only parsing).

(* Node info *)
Notation nodeSize := 3 (only parsing).
Notation next := 0 (only parsing). (* tagged pointer to the next node *)
Notation key := 1 (only parsing). (* key value *)
Notation rcu_dom := 2 (only parsing).

(* Cursor info *)
Notation cursorSize := 2 (only parsing).
Notation prev := 0 (only parsing).
Notation curr := 1 (only parsing).

Section harris_operations.
Variable (rcu : rcu_code).

(** For simplicity of the proof, we always have two sentinel nodes:
    one for minimal node and the other for maximal node.
    User must call `lookup`, `insert`, `delete` for `key` strictly between `m` and `M`. *)
Definition harris_new : val :=
  λ: ["m"; "M"; "dom"],
    (* Head sentinel node has one larger size to store the location of RCU *)
    let: "head" := new [ #nodeSize] in
    let: "tail" := new [ #nodeSize] in
    "head" +ₗ #next <- "tail";;
    "tail" +ₗ #next <- #null;;
    "head" +ₗ #key <- "m";;
    "tail" +ₗ #key <- "M";;
    "head" +ₗ #rcu_dom <- "dom";;
    "tail" +ₗ #rcu_dom <- "dom";;
    "head".

Definition harris_lookup (harris_find : val) : val :=
  λ: ["list"; "key"; "guard"],
    rcu.(guard_activate) ["guard"];;
    let: "dom" := ! ("list" +ₗ #2) in
    let: "cursor" := new [ #cursorSize] in
    "cursor" +ₗ #prev <- "list";;
    "cursor" +ₗ #curr <- !ᵃᶜ("list" +ₗ #next);;
    let: "result" := harris_find ["cursor"; "key"; "dom"] in
    rcu.(guard_deactivate) ["guard"];;
    new_delete.delete [ #cursorSize; "cursor"];;
    "result".

Definition harris_insert_inner (harris_find : val) : val :=
  rec: "loop" ["list"; "key"; "dom"] :=
    let: "cursor" := new [ #cursorSize] in
    "cursor" +ₗ #prev <- "list";;
    "cursor" +ₗ #curr <- !ᵃᶜ("list" +ₗ #next);;
    let: "result" := harris_find ["cursor"; "key"; "dom"] in
    let: "prev" := !("cursor" +ₗ #prev) in
    let: "curr" := !("cursor" +ₗ #curr) in
    new_delete.delete [ #cursorSize; "cursor"];;
    if: "result"
    then #false (* `key` already exists in the harris list, thus insertion fail *)
    else
      let: "node" := new [ #nodeSize] in
      "node" +ₗ #next <- "curr";;
      "node" +ₗ #key <- "key";;
      "node" +ₗ #rcu_dom <- "dom";;
      if: casʳᵃ("prev", "curr", "node")
      then #true
      else
        new_delete.delete [ #nodeSize; "node"];;
        "loop" ["list"; "key"; "dom"].

Definition harris_insert (harris_find : val) : val :=
  λ: ["list"; "key"; "guard"],
    rcu.(guard_activate) ["guard"];;
    let: "dom" := ! ("list" +ₗ #2) in
    let: "result" := (harris_insert_inner harris_find) ["list"; "key"; "dom"] in
    rcu.(guard_deactivate) ["guard"];;
    "result".

Definition harris_delete_inner (harris_find : val) : val :=
  rec: "loop" ["list"; "key"; "dom"] :=
    let: "cursor" := new [ #cursorSize] in
    "cursor" +ₗ #prev <- "list";;
    "cursor" +ₗ #curr <- !ᵃᶜ("list" +ₗ #next);;
    let: "result" := harris_find ["cursor"; "key"; "dom"] in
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
          (* Physical deletion *)
          if: casʳᵃ("prev" +ₗ #next, "curr", "next")
          then
            rcu.(rcu_domain_retire) ["dom"; "curr"; #nodeSize];;
            #true
          else
            #true
        else "loop" ["list"; "key"; "dom"]
      else (* `curr` is already logically deleted. Try again *)
        "loop" ["list"; "key"; "dom"]
    else #false. (* couldn't find `key` from the list. *)

Definition harris_delete (harris_find : val) : val :=
  λ: ["list"; "key"; "guard"],
    rcu.(guard_activate) ["guard"];;
    let: "dom" := ! ("list" +ₗ #2) in
    let: "result" := (harris_delete_inner harris_find) ["list"; "key"; "dom"] in
    rcu.(guard_deactivate) ["guard"];;
    "result".

End harris_operations.
