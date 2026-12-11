module

public import Mathlib
public import PiBase.Spaces.OrdinalOmega1Plus1

/-!
# Ordered space $\omega_1+1+\omega^*$ (S000141)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000141** — Ordered space `ω₁ + 1 + ω*` with the order topology, where `ω*` is `ω`
with the reverse order. -/
@[pibase topology S000141]
abbrev OrderedOmega1PlusOneReverseOmega := Lex (OrdinalOmega1Plus1 ⊕ ℕᵒᵈ)

instance : TopologicalSpace OrderedOmega1PlusOneReverseOmega :=
  Preorder.topology OrderedOmega1PlusOneReverseOmega

end PiBase
