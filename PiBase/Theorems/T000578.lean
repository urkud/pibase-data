module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.HasDispersionPoint

/-!
# T000578: Almost discrete ∧ Connected ⇒ Has a dispersion point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ∧ Connected ⇒ Has a dispersion point -/
@[pibase topology T000578]
theorem hasDispersionPoint_of_almostDiscreteSpace_of_preconnectedSpace (X : Type*)
    [TopologicalSpace X] [AlmostDiscreteSpace X] [PreconnectedSpace X] :
    HasDispersionPoint X := by
  obtain ⟨p, -, hp⟩ := AlmostDiscreteSpace.exists_point (X := X)
  refine { exists_dispersionPoint := ⟨p, ?_⟩ }
  have : DiscreteTopology ({p}ᶜ : Set X) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun ⟨x, hx⟩ ↦ ?_
    have : ({⟨x, hx⟩} : Set ({p}ᶜ : Set X)) = Subtype.val ⁻¹' {x} := by
      ext ⟨z, hz⟩; simp
    rw [this]
    exact (hp x hx).preimage continuous_subtypeVal
  infer_instance

end PiBase
