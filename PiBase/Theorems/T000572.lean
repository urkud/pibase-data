module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.DoorSpace

/-!
# T000572: Almost discrete ⇒ Door
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ⇒ Door -/
@[pibase topology T000572]
theorem doorSpace_of_almostDiscreteSpace (X : Type*) [TopologicalSpace X] [AlmostDiscreteSpace X] :
    DoorSpace X := by
  obtain ⟨p, hp, hiso⟩ := AlmostDiscreteSpace.exists_point (X := X)
  refine ⟨fun s => ?_⟩
  by_cases hps : p ∈ s
  · right
    rw [← isOpen_compl_iff]
    have : sᶜ = ⋃ x ∈ sᶜ, ({x} : Set X) := (biUnion_of_singleton _).symm
    rw [this]
    exact isOpen_biUnion fun x hx => hiso x (fun h => hx (h ▸ hps))
  · left
    have : s = ⋃ x ∈ s, ({x} : Set X) := (biUnion_of_singleton _).symm
    rw [this]
    exact isOpen_biUnion fun x hx => hiso x (fun h => hps (h ▸ hx))

end PiBase
