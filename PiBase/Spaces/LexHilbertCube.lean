module

public import Mathlib

/-!
# Lexicographically ordered Hilbert cube $[0,1]^\omega$ (S000212)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000212** — Lexicographically ordered Hilbert cube `[0,1]^ω` with the order topology. -/
@[pibase topology S000212]
abbrev LexHilbertCube := Lex (ℕ → unitInterval)

instance : TopologicalSpace LexHilbertCube := Preorder.topology LexHilbertCube

end PiBase
