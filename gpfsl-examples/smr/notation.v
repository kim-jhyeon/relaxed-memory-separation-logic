From gpfsl.lang Require Import notation.

Notation "e1 ≠ e2" := (UnOp NegOp (BinOp EqOp e1%E e2%E))
  (at level 70) : expr_scope.

Notation NULL := 0 (only parsing).
