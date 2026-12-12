module

public import Mathlib

/-!
# Telophase topology (S000065)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000065** — Telophase topology: the closed unit interval `[0,1]` with an additional
right endpoint `1*` (modeled by `unitInterval ⊕ Unit`, `inr () = 1*`), where `1*` has the
local basis `(a, 1) ∪ {1*}` for `a < 1`. -/
@[pibase topology S000065]
abbrev Telophase := WithTopology (unitInterval ⊕ Unit) <|
  generateFrom
    ({S | ∃ V : Set unitInterval, IsOpen V ∧ S = {x : (unitInterval ⊕ Unit) | ∃ t ∈ V, x = Sum.inl t}} ∪
      {S | ∃ a : ℝ, a < 1 ∧ S = {x : (unitInterval ⊕ Unit) | x = Sum.inr () ∨
        ∃ t : unitInterval, x = Sum.inl t ∧ a < t.val ∧ t.val < 1}})

end PiBase
