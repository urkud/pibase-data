module

public import Mathlib

/-!
# Ordinal space $\omega+\omega$ (S000033)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000033** — Ordinal space `ω + ω` with the order topology. -/
@[pibase topology S000033]
abbrev OrdinalOmegaPlusOmega := {o : Ordinal.{0} // o < ω + ω}

end PiBase
