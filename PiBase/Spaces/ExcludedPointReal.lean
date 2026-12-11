module

public import Mathlib
public import PiBase.Constructors

/-!
# Excluded point topology on $\mathbb R$ (S000013)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000013** — Excluded point topology on `ℝ` (`p = 0`). -/
@[pibase topology S000013]
structure ExcludedPointReal where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace ExcludedPointReal := excludedPointTopology (⟨0⟩ : ExcludedPointReal)

end PiBase
