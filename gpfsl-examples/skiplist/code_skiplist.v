From gpfsl.lang Require Export notation.
From gpfsl.logic Require Import repeat_loop new_delete atomic_exchange.

Notation null := (None &ₜ 0) (only parsing).

(* Node info *)
Notation nodeSize := 3 (only parsing).
Notation key := 0 (only parsing).
Notation next := 1 (only parsing).
Notation topLevel := 2 (only parsing).

(* Cursor info *)
Notation cursorSize := 3 (only parsing).
Notation pred := 0 (only parsing).
Notation curr := 1 (only parsing).
Notation succ := 2 (only parsing).

Section code_skiplist.

(** Skiplist functions
    1. `skiplist_new`: allocation of a new skiplist
    2. `skiplist_insert`: insertion of a new key
    3. `skiplist_delete`: deletion of a key
    4. `skiplist_contains`: wait-free search *)

Definition node_next_alloc : val :=
  rec: "loop" ["level"; "next"; "topLevel"] :=
    if: "topLevel" < "level"
    then #☠
    else
      "next" +ₗ "level" <- #null;;
      "loop" ["level" + #1; "next"; "topLevel"].

Definition node_alloc : val :=
  λ: ["key"; "topLevel"],
    let: "node" := new [ #nodeSize] in
    let: "next" := new ["topLevel" + #1] in
    "node" +ₗ #key <- "key";;
    "node" +ₗ #next <- "next";;
    "node" +ₗ #topLevel <- "topLevel";;
    node_next_alloc [ #0; "next"; "topLevel"];;
    "node".

Definition node_delete : val :=
  λ: ["node"],
    let: "topLevel" := !("node" +ₗ #topLevel) in
    let: "next" := !("node" +ₗ #next) in
    new_delete.delete ["topLevel" + #1; "next"];;
    new_delete.delete [ #nodeSize; "node"].

Definition skiplist_head_init : val :=
  rec: "loop" ["i"; "head"; "tail"; "ML"] :=
    if: "ML" < "i"
    then #☠
    else
      (!("head" +ₗ #next)) +ₗ "i" <- "tail";;
      "loop" ["i" + #1; "head"; "tail"; "ML"].

(** m, M : defines range of possible key values. key should be ∈ (m, M) (exclusive)
    ML   : maximum level of skiplist *)
Definition skiplist_new : val :=
  λ: ["m"; "M"; "ML"],
    let: "head" := node_alloc ["m"; "ML"] in
    let: "tail" := node_alloc ["M"; "ML"] in
    skiplist_head_init [ #0; "head"; "tail"; "ML"];;
    "head".

(* Advance `curr` and `succ` pointers until we reach `curr.key < key` *)
Definition skiplist_find_inner_level_inner : val :=
  rec: "loop" ["level"; "key"; "cursor"] :=
    let: "curr" := !("cursor" +ₗ #curr) in
    let: "curr_next" := !("curr" +ₗ #next) in
    let: "succ" := !ᵃᶜ("curr_next" +ₗ "level") in
    if: (tag "succ") = #0
    then
      (* Compare keys and decide whether to proceed or not *)
      if: !("curr" +ₗ #key) < "key"
      then
        (* Advance *)
        "cursor" +ₗ #pred <- "curr";;
        "cursor" +ₗ #curr <- "succ";;
        "loop" ["level"; "key"; "cursor"]
      else
        #true (* Iteration finished successfully *)
    else
      (* Perform physical deletion of the logically deleted node *)
      let: "pred" := !("cursor" +ₗ #pred) in
      let: "pred_next" := !("pred" +ₗ #next) in
      if: casʳᵉˡ("pred_next" +ₗ "level", "curr", "succ" `tag` #0)
      then
        (* Physical deletion success, now retry *)
        "cursor" +ₗ #curr <- !ᵃᶜ("pred_next" +ₗ "level") `tag` #0;;
        "loop" ["level"; "key"; "cursor"]
      else
        (* Physical deletion failed. Retry from the beginning *)
        #false.

(* Iterate from level=ML to level=0 *)
Definition skiplist_find_inner_level : val :=
  rec: "loop" ["level"; "key"; "preds"; "succs"; "cursor"] :=
    if: "level" < #0
    then #true (* Finished traversing to the bottom level *)
    else
      let: "pred" := !("cursor" +ₗ #pred) in
      let: "pred_next" := !("pred" +ₗ #next) in
      "cursor" +ₗ #curr <- !ᵃᶜ("pred_next" +ₗ "level") `tag` #0;;
      if: skiplist_find_inner_level_inner ["level"; "key"; "cursor"]
      then
        let: "pred" := !("cursor" +ₗ #pred) in
        let: "curr" := !("cursor" +ₗ #curr) in
        "preds" +ₗ "level" <- "pred";;
        "succs" +ₗ "level" <- "curr";;
        "loop" ["level" - #1; "key"; "preds"; "succs"; "cursor"]
      else
        (* Physical deletion failed. Retry from the beginning *)
        #false.

Definition skiplist_find_inner : val :=
  rec: "loop" ["list"; "ML"; "key"; "preds"; "succs"; "cursor"] :=
    "cursor" +ₗ #pred <- "list";;
    (* Do traversal from the uppermost level *)
    if: skiplist_find_inner_level ["ML"; "key"; "preds"; "succs"; "cursor"]
    then
      (* Traversal finished successfully *)
      let: "curr" := !("cursor" +ₗ #curr) in
      !("curr" +ₗ #key) = "key"
    else
      (* Physical deletion failed during traversal. Retry *)
      "loop" ["list"; "ML"; "key"; "preds"; "succs"; "cursor"].

(* `find` function of skiplist. Used by `insert` and `delete` *)
Definition skiplist_find : val :=
  λ: ["list"; "ML"; "key"; "preds"; "succs"],
    let: "cursor" := new [ #cursorSize] in
    let: "result" := skiplist_find_inner ["list"; "ML"; "key"; "preds"; "succs"; "cursor"] in
    new_delete.delete [ #cursorSize; "cursor"];;
    "result".

Definition skiplist_insert_next_set : val :=
  rec: "loop" ["node"; "level"; "topLevel"; "succs"] :=
    if: "topLevel" < "level"
    then #☠
    else
      let: "node_next" := !("node" +ₗ #next) in
      "node_next" +ₗ "level" <- !("succs" +ₗ "level");;
      "loop" ["node"; "level" + #1; "topLevel"; "succs"].

Definition skiplist_insert_upper_level : val :=
  rec: "loop" ["list"; "ML"; "key"; "preds"; "succs"; "topLevel"; "level"; "node"] :=
    if: "topLevel" < "level"
    then #☠
    else
      let: "pred" := !("preds" +ₗ "level") in
      let: "succ" := !("succs" +ₗ "level") in
      let: "pred_next" := !("pred" +ₗ #next) in
      if: casʳᵉˡ("pred_next" +ₗ "level", "succ", "node")
      then
        (* Insertion at `level` success. Go to next level *)
        "loop" ["list"; "ML"; "key"; "preds"; "succs"; "topLevel"; "level" + #1; "node"]
      else
        (* Insertion at `level` failed. Retry this level *)
        skiplist_find ["list"; "ML"; "key"; "preds"; "succs"];;
        "loop" ["list"; "ML"; "key"; "preds"; "succs"; "topLevel"; "level"; "node"].

Definition skiplist_insert_inner : val :=
  rec: "loop" ["list"; "ML"; "key"; "preds"; "succs"; "topLevel"] :=
    if: skiplist_find ["list"; "ML"; "key"; "preds"; "succs"]
    then #false (* Insertion fails if `key` already exists *)
    else
      let: "node" := node_alloc ["key"; "topLevel"] in
      skiplist_insert_next_set ["node"; #0; "topLevel"; "succs"];;
      (* Insert the new node in the bottom level *)
      let: "pred" := !("preds" +ₗ #0) in
      let: "succ" := !("succs" +ₗ #0) in
      let: "pred_next" := !("pred" +ₗ #next) in
      if: casʳᵃ("pred_next" +ₗ #0, "succ", "node") (* Commit point for successful insertion *)
      then
        (* Insertion success, then do insertion on upper levels *)
        skiplist_insert_upper_level ["list"; "ML"; "key"; "preds"; "succs"; "topLevel"; #1; "node"];;
        #true
      else
        (* Insertion failed. Try again *)
        node_delete ["node"];;
        "loop" ["list"; "ML"; "key"; "preds"; "succs"; "topLevel"].

Definition skiplist_insert : val :=
  λ: ["list"; "ML"; "key"; "topLevel"],
    let: "preds" := new ["ML" + #1] in
    let: "succs" := new ["ML" + #1] in
    let: "result" := skiplist_insert_inner ["list"; "ML"; "key"; "preds"; "succs"; "topLevel"] in
    new_delete.delete ["ML" + #1; "preds"];;
    new_delete.delete ["ML" + #1; "succs"];;
    "result".

Definition skiplist_delete_upper_level : val :=
  rec: "loop" ["level"; "node"] :=
    if: "level" = #0
    then #☠
    else
      let: "next" := !("node" +ₗ #next) in
      let: "succ" := !ʳˡˣ("next" +ₗ "level") in
      if: (tag "succ") = #0
      then
        (* Do logical deletion and try again *)
        casʳˡˣ("next" +ₗ "level", "succ", "succ" `tag` #1);;
        "loop" ["level"; "node"]
      else
        (* This level is already logically deleted. Go to next level *)
        "loop" ["level" - #1; "node"].

Definition skiplist_delete_bottom_level : val :=
  rec: "loop" ["list"; "ML"; "key"; "preds"; "succs"; "node"; "succ"] :=
    let: "node_next" := !("node" +ₗ #next) in
    let: "result" := casʳᵃ("node_next" +ₗ #0, "succ", "succ" `tag` #1) in
    (* This must be acquire load because we will return `false` if `tag == 1` *)
    (* In this case, we should synchronize with the thread who wrote this tagged message *)
    let: "succ" := !ᵃᶜ("node_next" +ₗ #0) in
    if: "result"
    then
      skiplist_find ["list"; "ML"; "key"; "preds"; "succs"];;
      #true
    else
      if: (tag "succ") = #0
      then
        (* Try again *)
        "loop" ["list"; "ML"; "key"; "preds"; "succs"; "node"; "succ"]
      else
        (* This node is already logically deleted. *)
        #false.

Definition skiplist_delete_inner : val :=
  rec: "loop" ["list"; "ML"; "key"; "preds"; "succs"] :=
    if: skiplist_find ["list"; "ML"; "key"; "preds"; "succs"]
    then
      let: "node" := !("succs" +ₗ #0) in
      let: "node_topLevel" := !("node" +ₗ #topLevel) in
      (* First, logically delete `node` on all levels but the bottom level *)
      skiplist_delete_upper_level ["node_topLevel"; "node"];;
      (* Now, try logical deletion on the bottom level *)
      let: "node_next" := !("node" +ₗ #next) in
      let: "succ" := !ʳˡˣ("node_next" +ₗ #0) `tag` #0 in
      skiplist_delete_bottom_level ["list"; "ML"; "key"; "preds"; "succs"; "node"; "succ"]
    else #false. (* Deletion fails if `key` does not exist *)

Definition skiplist_delete : val :=
  λ: ["list"; "ML"; "key"],
    let: "preds" := new ["ML" + #1] in
    let: "succs" := new ["ML" + #1] in
    let: "result" := skiplist_delete_inner ["list"; "ML"; "key"; "preds"; "succs"] in
    new_delete.delete ["ML" + #1; "preds"];;
    new_delete.delete ["ML" + #1; "succs"];;
    "result".

Definition skiplist_contains_level_inner : val :=
  rec: "loop" ["key"; "cursor"; "level"] :=
    let: "curr" := !("cursor" +ₗ #curr) in
    let: "curr_next" := !("curr" +ₗ #next) in
    let: "succ" := !ᵃᶜ("curr_next" +ₗ "level") in
    if: (tag "succ") = #0
    then
      (* Find untagged node. Compare key values *)
      if: !("curr" +ₗ #key) < "key"
      then
        "cursor" +ₗ #pred <- "curr";;
        "cursor" +ₗ #curr <- "succ";;
        "loop" ["key"; "cursor"; "level"]
      else
        #☠
    else
      (* Find tagged pointer. Keep going *)
      let: "curr" := !ᵃᶜ("curr_next" +ₗ "level") `tag` #0 in
      "cursor" +ₗ #curr <- "curr";;
      "loop" ["key"; "cursor"; "level"].

Definition skiplist_contains_level : val :=
  rec: "loop" ["key"; "cursor"; "level"] :=
    if: "level" < #0
    then
      (* Traversal finished successfully *)
      let: "curr" := !("cursor" +ₗ #curr) in
      !("curr" +ₗ #key) = "key"
    else
      let: "pred" := !("cursor" +ₗ #pred) in
      let: "pred_next" := !("pred" +ₗ #next) in
      let: "curr" := !ᵃᶜ("pred_next" +ₗ "level") `tag` #0 in
      "cursor" +ₗ #curr <- "curr";;
      skiplist_contains_level_inner ["key"; "cursor"; "level"];;
      "loop" ["key"; "cursor"; "level" - #1].

Definition skiplist_contains : val :=
  λ: ["list"; "ML"; "key"],
    let: "cursor" := new [ #cursorSize] in
    "cursor" +ₗ #pred <- "list";;
    let: "result" := skiplist_contains_level ["key"; "cursor"; "ML"] in
    new_delete.delete [ #cursorSize; "cursor"];;
    "result".

End code_skiplist.
