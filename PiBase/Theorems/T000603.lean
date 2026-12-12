module

public import Mathlib
public import PiBase.Properties.DensityLeContinuum

/-!
# T000603: Separable ⇒ Density $\leq\mathfrak c$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Separable ⇒ Density $\leq\mathfrak c$ -/
@[pibase topology T000603]
theorem densityLeContinuum_of_separableSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] :
    DensityLeContinuum X := by
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense X
  refine ⟨⟨D, hDd, ?_⟩⟩
  exact (Cardinal.mk_le_aleph0_iff.2 hD.to_subtype).trans Cardinal.aleph0_le_continuum

end PiBase
