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
structure KhalimskyLine where
  /-- an integer -/
  val : ℤ

instance : TopologicalSpace KhalimskyLine :=
  generateFrom
    ({S | ∃ i : ℤ, S = {x : KhalimskyLine | x.val = 2 * i - 1 ∨ x.val = 2 * i ∨ x.val = 2 * i + 1}} ∪
      {S | ∃ i : ℤ, S = {x : KhalimskyLine | x.val = 2 * i + 1}})

end PiBase
