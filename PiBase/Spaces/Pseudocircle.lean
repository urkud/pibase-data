module

public import Mathlib

/-!
# Pseudocircle (S000213)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000213** — Pseudocircle: the complete bipartite poset `K_{2,2}` (`{0,1,2,3}` with
bottom elements `0,2` and top elements `1,3`) with the Alexandrov topology. The open sets
are `{∅, {1}, {3}, {1,3}, {0,1,3}, {1,2,3}, X}`. -/
@[pibase topology S000213]
structure Pseudocircle where
  /-- the underlying point of `Fin 4` -/
  val : Fin 4

instance : TopologicalSpace Pseudocircle :=
  generateFrom
    ({{x : Pseudocircle | x.val = 1}} ∪ {{x : Pseudocircle | x.val = 3}} ∪
      {{x : Pseudocircle | x.val = 0 ∨ x.val = 1 ∨ x.val = 3}} ∪
      {{x : Pseudocircle | x.val = 1 ∨ x.val = 2 ∨ x.val = 3}})

end PiBase
