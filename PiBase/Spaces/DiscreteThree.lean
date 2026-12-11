module

public import Mathlib

/-!
# Discrete topology on $\{0,1,2\}$ (S000189)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000189** — Discrete topology on `{0,1,2}`. -/
@[pibase topology S000189]
abbrev DiscreteThree := Fin 3

end PiBase
