module

public import Mathlib

/-!
# Compact Complement Topology for the Euclidean Real Numbers (S000019)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000019** — Compact complement topology on `ℝ`:
`U` is open iff `U = ∅` or its (Euclidean) complement is compact. -/
@[pibase topology S000019]
abbrev CompactComplementReal := WithTopology ℝ <|
  generateFrom {S | ∃ K : Set ℝ, IsCompact K ∧ S = {x : ℝ | x ∉ K}}

end PiBase
