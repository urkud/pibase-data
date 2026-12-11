module

public import Mathlib

/-!
# Indiscrete topology on $\{0,1,2\}$ (S000190)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000190** — Indiscrete topology on `{0,1,2}`. -/
@[pibase topology S000190]
abbrev IndiscreteThree := WithTopology (Fin 3) ⊤

end PiBase
