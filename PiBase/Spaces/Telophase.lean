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
local basis `(a, 1) ∪ {1*}`. -/
@[pibase topology S000065]
structure Telophase where
  /-- a point of `[0,1] ⊕ {1*}` -/
  val : unitInterval ⊕ Unit

instance : TopologicalSpace Telophase :=
  generateFrom
    ({S | ∃ V : Set unitInterval, IsOpen V ∧ S = {x : Telophase | ∃ t ∈ V, x.val = Sum.inl t}} ∪
      {S | ∃ a : ℝ, S = {x : Telophase | x.val = Sum.inr () ∨
        ∃ t : unitInterval, x.val = Sum.inl t ∧ a < t.val ∧ t.val < 1}})

end PiBase
