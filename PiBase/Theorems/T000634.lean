module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.HasClosedPoint

/-!
# T000634: Almost discrete ⇒ Has a closed point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ⇒ Has a closed point -/
@[pibase topology T000634]
theorem hasClosedPoint_of_almostDiscreteSpace (X : Type*) [TopologicalSpace X]
    [AlmostDiscreteSpace X] :
    HasClosedPoint X := by
  obtain ⟨p, -, hp⟩ := AlmostDiscreteSpace.exists_point (X := X)
  refine ⟨p, ?_⟩
  rw [← isOpen_compl_iff]
  have : ({p}ᶜ : Set X) = ⋃ x ∈ ({p}ᶜ : Set X), {x} := by
    ext x
    simp
  rw [this]
  exact isOpen_biUnion fun x hx => hp x hx

end PiBase
