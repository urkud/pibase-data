module

public import Mathlib

/-!
# Ordinal space $\omega+\omega+1$ (S000034)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000034** — Ordinal space `ω + ω + 1` with the order topology. -/
@[pibase topology S000034]
abbrev OrdinalOmegaPlusOmegaPlusOne := {o : Ordinal.{0} // o ≤ ω + ω}

end PiBase
