From gpfsl.lang Require Export notation.
From gpfsl.logic Require Import repeat_loop new_delete atomic_exchange.

Section peterson_code.

Definition peterson_new : val :=
  λ: [],
    (* m = (flag, flag, yield) *)
    let: "m" := new [ #3] in
    "m" +ₗ #0 <- #0 ;;
    "m" +ₗ #1 <- #0 ;;
    "m".

Definition peterson_acquire : val :=
  λ: ["m"; "us"],
    let: "them" := #1 - "us" in
    "m" +ₗ "us" <-ʳˡˣ #1 ;;
    FenceSC ;;
    "m" +ₗ #2 <-ʳˡˣ "us" ;;
    FenceSC ;;
    repeat:
      if: !ᵃᶜ("m" +ₗ "them") = #0
      then #true
      else if: !ᵃᶜ("m" +ₗ #2) = "them"
      then #true
      else #false.

Definition peterson_release : val :=
  λ: ["m"; "us"],
    "m" +ₗ "us" <-ʳᵉˡ #0.

End peterson_code.
