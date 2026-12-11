module

public import Mathlib
public import PiBase.Constructors

/-!
# Particular point topology on a three-point set (S000007)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000007** — Particular point topology on a three-point set (`p = 0`). -/
@[pibase topology S000007]
structure ParticularPointThree where
  /-- the underlying point of `Fin 3` -/
  val : Fin 3

instance : TopologicalSpace ParticularPointThree := particularPointTopology (⟨0⟩ : ParticularPointThree)

end PiBase
