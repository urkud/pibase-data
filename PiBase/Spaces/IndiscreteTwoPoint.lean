module

public import Mathlib

/-!
# Indiscrete topology on $\{0,1\}$ (S000004)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000004** — Indiscrete topology on `{0,1}`. -/
@[pibase topology S000004]
structure IndiscreteTwoPoint where
  /-- the underlying point of `Fin 2` -/
  val : Fin 2

instance : TopologicalSpace IndiscreteTwoPoint := ⊤

end PiBase
