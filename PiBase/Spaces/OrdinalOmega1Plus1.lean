module

public import Mathlib

/-!
# Ordinal space $\omega_1+1$ (S000036)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000036** — Ordinal space `ω₁ + 1` (`[0, ω₁]`) with the order topology. -/
@[pibase topology S000036]
abbrev OrdinalOmega1Plus1 := {o : Ordinal.{0} // o ≤ ω₁}

end PiBase
