module

public import Mathlib

/-!
# Nested interval topology (S000044)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000044** — Nested interval topology on `(0,1)`:
the topology `{∅, X} ∪ {(0, n/(n+1)) : n ≥ 1}`. -/
@[pibase topology S000044]
structure NestedInterval where
  /-- a real number in `(0,1)` -/
  val : ℝ
  /-- proof the value lies in `(0,1)` -/
  mem : 0 < val ∧ val < 1

instance : TopologicalSpace NestedInterval :=
  generateFrom
    {S | ∃ n : ℕ, 1 ≤ n ∧ S = {x : NestedInterval | x.val < (n : ℝ) / (n + 1)}}

end PiBase
