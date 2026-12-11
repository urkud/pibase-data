module

public import Mathlib

/-!
# Discrete topology on $\omega$ (S000002)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000002** — Discrete topology on `ω`.
The natural numbers `ℕ` carry their (standard) discrete topology. -/
@[pibase topology S000002]
abbrev DiscreteNat : Type := ℕ

end PiBase
