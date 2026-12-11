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
structure ThreePointBasisZeroOne where
  /-- the underlying point of `Fin 3` -/
  val : Fin 3

instance : TopologicalSpace ThreePointBasisZeroOne :=
  generateFrom {S | S = {x : ThreePointBasisZeroOne | x.val = 0 ∨ x.val = 1}}

end PiBase
