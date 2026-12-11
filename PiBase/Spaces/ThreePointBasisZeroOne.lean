module

public import Mathlib

/-!
# Three-point set with the basis $\{\{0,1\},X\}$ (S000204)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000204** — `{0,1,2}` with the basis `{{0,1}, X}`, i.e. open sets `{∅, {0,1}, X}`. -/
@[pibase topology S000204]
abbrev ThreePointBasisZeroOne := WithTopology (Fin 3) <|
  generateFrom {S | S = {x : (Fin 3) | x = 0 ∨ x = 1}}

end PiBase
