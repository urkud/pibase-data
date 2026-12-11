module

public import Mathlib
public import PiBase.Spaces.OrdinalOmega1

/-!
# Lexicographically ordered $\mathbb Z^{\omega_1}$ (S000214)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000214** — Lexicographically ordered `ℤ^{ω₁}` with the order topology. -/
@[pibase topology S000214]
abbrev LexZOmega1 := Lex (OrdinalOmega1 → ℤ)

noncomputable instance : TopologicalSpace LexZOmega1 := Preorder.topology LexZOmega1

end PiBase
