module

public import Mathlib

/-!
# Khalimsky line (S000051)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000051** — Khalimsky line (digital line) on `ℤ`: the topology with basis
`{2i-1, 2i, 2i+1}` and `{2i+1}` for `i ∈ ℤ`. -/
@[pibase topology S000051]
abbrev KhalimskyLine := WithTopology ℤ <|
  generateFrom
    ({S | ∃ i : ℤ, S = {x : ℤ | x = 2 * i - 1 ∨ x = 2 * i ∨ x = 2 * i + 1}} ∪
      {S | ∃ i : ℤ, S = {x : ℤ | x = 2 * i + 1}})

end PiBase
