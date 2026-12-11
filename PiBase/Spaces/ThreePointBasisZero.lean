module

public import Mathlib

/-!
# Three-point set with the basis $\{\{0\},X\}$ (S000203)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000203** — `{0,1,2}` with the basis `{{0}, X}`, i.e. open sets `{∅, {0}, X}`. -/
@[pibase topology S000203]
structure ThreePointBasisZero where
  /-- the underlying point of `Fin 3` -/
  val : Fin 3

instance : TopologicalSpace ThreePointBasisZero :=
  generateFrom {S | S = {x : ThreePointBasisZero | x.val = 0}}

end PiBase
