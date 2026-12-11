module

public import Mathlib

/-!
# Interlocking interval topology (S000046)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000046** — Interlocking interval topology on `(0,∞) ∖ ℤ`:
the topology with subbasis `S_n = (0, 1/n) ∪ (n, n+1)` for `n ≥ 1`. -/
@[pibase topology S000046]
structure InterlockingInterval where
  /-- a positive non-integer real number -/
  val : ℝ
  /-- proof the value is positive -/
  pos : 0 < val
  /-- proof the value is not an integer -/
  not_int : ∀ k : ℤ, (k : ℝ) ≠ val

instance : TopologicalSpace InterlockingInterval :=
  generateFrom
    {S | ∃ n : ℕ, 1 ≤ n ∧ S = {x : InterlockingInterval |
      (x.val < 1 / (n : ℝ)) ∨ ((n : ℝ) < x.val ∧ x.val < n + 1)}}

end PiBase
