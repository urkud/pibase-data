module

public import Mathlib

/-!
# Odd-Even Topology (S000005)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000005** — Odd-Even topology on `ℕ`:
the topology with basis the pairs `{2k-1, 2k}` for `k ≥ 1`. -/
@[pibase topology S000005]
structure OddEven where
  /-- the underlying natural number -/
  val : ℕ

instance : TopologicalSpace OddEven :=
  generateFrom {S | ∃ k : ℕ, 1 ≤ k ∧ S = {x : OddEven | x.val = 2 * k - 1 ∨ x.val = 2 * k}}

end PiBase
