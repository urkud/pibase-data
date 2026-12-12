module

public import Mathlib
public import PiBase.Properties.CutPointSpace
public import PiBase.Properties.HasCutPoint
public import PiBase.Properties.HomogeneousSpace

/-!
# T000636: Has a cut point ∧ Homogeneous ⇒ Cut point space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a cut point ∧ Homogeneous ⇒ Cut point space -/
@[pibase topology T000636]
theorem cutPointSpace_of_hasCutPoint_of_homogeneousSpace (X : Type*) [TopologicalSpace X]
    [HasCutPoint X] [HomogeneousSpace X] :
    CutPointSpace X := by
  obtain ⟨p, hp⟩ := HasCutPoint.exists_cutPoint (X := X)
  refine { nonempty := ⟨p⟩, not_isPreconnected := fun q hq => hp ?_ }
  obtain ⟨φ, hφ⟩ := HomogeneousSpace.exists_homeomorph q p
  have h1 := hq.image φ φ.continuous.continuousOn
  have : φ '' ({q}ᶜ : Set X) = {p}ᶜ := by
    rw [show (φ : X → X) = φ.toEquiv from rfl, Equiv.image_compl, Set.image_singleton]
    simp [hφ]
  rwa [this] at h1

end PiBase
