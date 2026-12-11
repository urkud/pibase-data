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
abbrev Pseudocircle := WithTopology (Fin 4) <|
  generateFrom
    ({{x : (Fin 4) | x = 1}} ∪ {{x : (Fin 4) | x = 3}} ∪
      {{x : (Fin 4) | x = 0 ∨ x = 1 ∨ x = 3}} ∪
      {{x : (Fin 4) | x = 1 ∨ x = 2 ∨ x = 3}})

end PiBase
