module

public import Mathlib
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.HasGroupTopology

/-!
# T000444: Has a group topology ∧ Has multiple points ⇒ ¬Fixed point property
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a group topology ∧ Has multiple points ⇒ ¬Fixed point property -/
@[pibase topology T000444]
theorem not_fixedPointProperty_of_hasGroupTopology_of_nontrivial (X : Type*) [TopologicalSpace X]
    [HasGroupTopology X] [Nontrivial X] :
    ¬FixedPointProperty X := by
  intro hX
  obtain ⟨_, _⟩ := HasGroupTopology.exists_group (X := X)
  obtain ⟨g, hg⟩ := exists_ne (1 : X)
  obtain ⟨x, hx⟩ := FixedPointProperty.exists_fixed
    ⟨fun x ↦ g * x, continuous_const.mul continuous_id⟩
  exact hg (by simpa using hx)

end PiBase
