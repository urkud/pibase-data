module

public import Mathlib

/-!
# Lexicographically ordered unit square $[0,1]^2$ (S000041)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000041** — Lexicographically ordered unit square `[0,1]²` with the order topology. -/
@[pibase topology S000041]
abbrev LexUnitSquare := unitInterval ×ₗ unitInterval

instance : TopologicalSpace LexUnitSquare := Preorder.topology LexUnitSquare

end PiBase
