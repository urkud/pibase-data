module

public import Mathlib
public import PiBase.Constructors

/-!
# Particular point topology on $\mathbb R$ (S000009)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000009** — Particular point topology on `ℝ` (`p = 0`). -/
@[pibase topology S000009]
structure ParticularPointReal where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace ParticularPointReal := particularPointTopology (⟨0⟩ : ParticularPointReal)

end PiBase
