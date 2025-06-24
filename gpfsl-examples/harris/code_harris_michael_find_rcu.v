From gpfsl.lang Require Export notation.
From gpfsl.logic Require Import repeat_loop new_delete atomic_exchange.
From gpfsl.examples.smr Require Import rcu.base_spec.

(* Node info *)
Notation nodeSize := 3 (only parsing).
Notation next := 0 (only parsing). (* tagged pointer to the next node *)
Notation key := 1 (only parsing). (* real data *)
Notation rcu_dom := 2 (only parsing).

(* Information of cursor internally used in `harris_michael_find` and `harris_michael_find_inner` *)
Notation intCursorSize := 3 (only parsing).
Notation prev := 0 (only parsing).
Notation curr := 1 (only parsing).
Notation found := 2 (only parsing).

Section harris_michael_find.
Variable (rcu : rcu_code).

Definition harris_michael_find_inner : val :=
  rec: "loop" ["icursor"; "key"; "dom"] :=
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
        "loop" ["icursor"; "key"; "dom"]
      else
        "icursor" +ₗ #found <- "node_key" = "key";;
        #true
    else
      (* If we find a tagged pointer, then try physical deletion *)
      let: "nextptr" := "next" `tag` #0 in
      if: casʳᵃ(!("icursor" +ₗ #prev), "curr_node", "nextptr")
      then
        rcu.(rcu_domain_retire) ["dom"; "curr_node"; #nodeSize];;
        "icursor" +ₗ #curr <- "nextptr";;
        "loop" ["icursor"; "key"; "dom"]
      else
        #false. (* If physical deletion fails, then this loop fails *)

Definition harris_michael_find : val :=
  rec: "loop" ["cursor"; "key"; "dom"] :=
    let: "icursor" := new [ #intCursorSize] in
    "icursor" +ₗ #prev <- !("cursor" +ₗ #prev);;
    "icursor" +ₗ #curr <- !("cursor" +ₗ #curr);;
    if: harris_michael_find_inner ["icursor"; "key"; "dom"]
    then
      "cursor" +ₗ #prev <- !("icursor" +ₗ #prev);;
      "cursor" +ₗ #curr <- !("icursor" +ₗ #curr);;
      let: "found" := !("icursor" +ₗ #found) in
      new_delete.delete [ #intCursorSize; "icursor"];;
      "found"
    else
      new_delete.delete [ #intCursorSize; "icursor"];;
      "loop" ["cursor"; "key"; "dom"].

End harris_michael_find.
