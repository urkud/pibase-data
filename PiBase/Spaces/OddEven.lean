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
abbrev OddEven := WithTopology ℕ <|
  generateFrom {S | ∃ k : ℕ, 1 ≤ k ∧ S = {x : ℕ | x = 2 * k - 1 ∨ x = 2 * k}}

end PiBase
