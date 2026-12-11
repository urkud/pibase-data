module

public import Mathlib

/-!
# Odd-Even Topology (S000005)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000005** — Odd-Even topology on `ℕ`:
the topology with basis the pairs `{2k, 2k+1}` (π-Base uses `{2k-1, 2k}` on the positive
integers). -/
@[pibase topology S000005]
abbrev OddEven := WithTopology ℕ <|
  generateFrom {S | ∃ k : ℕ, S = {2 * k, 2 * k + 1}}

end PiBase
