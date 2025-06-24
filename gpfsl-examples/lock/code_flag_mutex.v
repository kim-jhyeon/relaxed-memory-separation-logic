From gpfsl.lang Require Export notation.
From gpfsl.logic Require Import repeat_loop new_delete atomic_exchange.

Section flag_mutex_code.

Definition flag_mutex_new : val :=
  λ: [],
    let: "m" := new [ #2] in
    "m" +ₗ #0 <- #0 ;;
    "m" +ₗ #1 <- #0 ;;
    "m".

Definition flag_mutex_try_acquire : val :=
  λ: ["us"; "them"],
    "us" <-ʳˡˣ #1 ;;
    FenceSC ;;
    if: !ᵃᶜ "them"
    then "us" <-ʳᵉˡ #0;; #false
    else #true.

Definition flag_mutex_release : val :=
  λ: ["us"],
    "us" <-ʳᵉˡ #0.

End flag_mutex_code.
