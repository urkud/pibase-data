module

public import Mathlib
public import PiBase.Properties.MengerSpace
public import PiBase.Properties.RothbergerSpace

/-!
# T000160: Rothberger ⇒ Menger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Rothberger ⇒ Menger -/
@[pibase topology T000160]
theorem mengerSpace_of_rothbergerSpace (X : Type*) [TopologicalSpace X] [RothbergerSpace X] :
    MengerSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒱, h𝒱, hB⟩ := RothbergerSpace.selection 𝒰 h𝒰
  exact ⟨𝒱, fun n ↦ ⟨(h𝒱 n).1, (h𝒱 n).2.finite⟩, hB⟩

end PiBase
