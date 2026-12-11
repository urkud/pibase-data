module

public import Mathlib

/-!
# Double arrow space (S000093)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000093** — Double arrow space: `([0,1] × {0,1}) ∖ {(0,0), (1,1)}` with the order
topology of the lexicographic order. -/
@[pibase topology S000093]
abbrev DoubleArrow :=
  {p : unitInterval ×ₗ Bool //
    ¬ ((ofLex p).1 = 0 ∧ (ofLex p).2 = false) ∧ ¬ ((ofLex p).1 = 1 ∧ (ofLex p).2 = true)}

instance : TopologicalSpace DoubleArrow := Preorder.topology DoubleArrow

end PiBase
