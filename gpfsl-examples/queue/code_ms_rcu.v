From gpfsl.lang Require Export notation.
From gpfsl.logic Require Import repeat_loop new_delete.
From gpfsl.examples.smr Require Import rcu.base_spec.

Require Import iris.prelude.options.

Notation link := 0 (only parsing).
Notation data := 1 (only parsing).
Notation head := 0 (only parsing).
Notation tail := 1 (only parsing).
Notation domain := 2 (only parsing).

Notation null := 0 (only parsing).
Notation EMPTY := 0 (only parsing).
Notation FAIL_RACE := (-1)%Z (only parsing).

Section code_ms_rcu.
Variable (rcu : rcu_code).

Definition new_queue : val :=
  λ: ["dom"],
    let: "s" := new [ #2] in
    "s" +ₗ #link <- #null ;;
    "s" +ₗ #data <- #1 ;; (* Dummy data *)
    let: "q" := new [ #3] in
    let: "head" := new [ #1] in
    let: "tail" := new [ #1] in
    "head" <- "s";;
    "tail" <- "s";;
    "q" +ₗ #head <- "head" ;;
    "q" +ₗ #tail <- "tail" ;;
    "q" +ₗ #domain <- "dom";;
    "q"
  .

Definition find_tail : val :=
  λ: ["q"],
    let: "tail" := !ᵃᶜ (! ("q" +ₗ #tail)) in
    let: "next" := !ᵃᶜ ("tail" +ₗ #link) in
      if: "next" = #null
      then "tail"
      else
        casʳᵉˡ(! ("q" +ₗ #tail), "tail", "next");;
        #false
  .

Definition try_enq : val :=
  λ: ["q"; "x"],
    let: "n" := new [ #2] in
    "n" +ₗ #data <- "x" ;;
    "n" +ₗ #link <- #null ;;
    let: "t" := (repeat: (find_tail ["q"])) in
    if: casʳᵉˡ("t" +ₗ #link, #null, "n")
    then casʳᵉˡ(! ("q" +ₗ #tail), "t", "n");; #true
    else new_delete.delete [ #2; "n"];; #false
  .

Definition enqueue_inner : val :=
  rec: "loop" ["q"; "x"] :=
    if: try_enq ["q"; "x"]
    then #☠
    else "loop" ["q"; "x"].

Definition enqueue : val :=
  rec: "try" ["q"; "x"; "guard"] :=
    rcu.(guard_activate) ["guard"];;
    enqueue_inner ["q"; "x"];;
    rcu.(guard_deactivate) ["guard"];;
    #☠.

Definition try_deq_move_tail : val :=
  λ: ["q"; "head"; "next"],
    let: "tail" := !ʳˡˣ (! ("q" +ₗ #tail)) in
    if: "tail" = "head"
    then casʳᵉˡ(! ("q" +ₗ #tail), "tail", "next");; #☠
    else #☠.

Definition try_deq : val :=
  rec: "loop" ["q"] :=
    let: "s" := !ᵃᶜ (! ("q" +ₗ #head)) in
    let: "n" := !ᵃᶜ ("s" +ₗ #link) in
    if: "n" = #null
    then #EMPTY
    else
      (* Move tail if it is stail *)
      try_deq_move_tail ["q"; "s"; "n"];;
      if: casʳᵉˡ(! ("q" +ₗ #head), "s", "n")
      then
        let: "dom" := ! ("q" +ₗ #domain) in
        rcu.(rcu_domain_retire) ["dom"; "s"; #2];;
        ! ("n" +ₗ #data)
      else #FAIL_RACE.

Definition dequeue_inner : val :=
  rec: "loop" ["q"] :=
    let: "n" := try_deq ["q"] in
    if: #EMPTY ≤ "n"
    then "n"
    else "loop" ["q"].

(* Keep retrying if FAIL_RACE *)
Definition dequeue : val :=
  λ: ["q"; "guard"],
    rcu.(guard_activate) ["guard"];;
    let: "result" := dequeue_inner ["q"] in
    rcu.(guard_deactivate) ["guard"];;
    "result".

End code_ms_rcu.
