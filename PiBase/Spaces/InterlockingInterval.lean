module

public import Mathlib

/-!
# Interlocking interval topology (S000046)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- The underlying set of `InterlockingInterval`. -/
abbrev InterlockingInterval.Carrier := {x : ℝ // 0 < x ∧ ∀ k : ℤ, (k : ℝ) ≠ x}

/-- **S000046** — Interlocking interval topology on `(0,∞) ∖ ℤ`:
the topology with subbasis `S_n = (0, 1/n) ∪ (n, n+1)` for `n ≥ 1`. -/
@[pibase topology S000046]
abbrev InterlockingInterval := WithTopology InterlockingInterval.Carrier <|
  generateFrom
    {S | ∃ n : ℕ, 1 ≤ n ∧ S = {x : InterlockingInterval.Carrier |
      (x.val < 1 / (n : ℝ)) ∨ ((n : ℝ) < x.val ∧ x.val < n + 1)}}

end PiBase
