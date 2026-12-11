module

public import Mathlib
public import PiBase.Constructors

/-!
# Excluded Point Topology on a Three-Point Set (S000011)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000011** — Excluded point topology on a three-point set (`p = 0`). -/
@[pibase topology S000011]
structure ExcludedPointThree where
  /-- the underlying point of `Fin 3` -/
  val : Fin 3

instance : TopologicalSpace ExcludedPointThree := excludedPointTopology (⟨0⟩ : ExcludedPointThree)

end PiBase
