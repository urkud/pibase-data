module

public import Mathlib

/-!
# Ordinal space $\omega_1$ (S000035)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000035** — Ordinal space `ω₁` (`[0, ω₁)`) with the order topology. -/
@[pibase topology S000035]
abbrev OrdinalOmega1 := {o : Ordinal.{0} // o < ω₁}

end PiBase
