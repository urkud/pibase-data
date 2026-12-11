module

public import Mathlib

/-!
# Nested interval topology (S000044)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- The underlying set of `NestedInterval`. -/
abbrev NestedInterval.Carrier := {x : ℝ // 0 < x ∧ x < 1}

/-- **S000044** — Nested interval topology on `(0,1)`:
the topology `{∅, X} ∪ {(0, n/(n+1)) : n ≥ 1}`. -/
@[pibase topology S000044]
abbrev NestedInterval := WithTopology NestedInterval.Carrier <|
  generateFrom
    {S | ∃ n : ℕ, 1 ≤ n ∧ S = {x : NestedInterval.Carrier | x.val < (n : ℝ) / (n + 1)}}

end PiBase
