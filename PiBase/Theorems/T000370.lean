module

public import Mathlib
public import PiBase.Properties.KMengerSpace
public import PiBase.Properties.KRothbergerSpace

/-!
# T000370: $k$-Rothberger ⇒ $k$-Menger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $k$-Rothberger ⇒ $k$-Menger -/
@[pibase topology T000370]
theorem kMengerSpace_of_kRothbergerSpace (X : Type*) [TopologicalSpace X] [KRothbergerSpace X] :
    KMengerSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒱, h𝒱, hB⟩ := KRothbergerSpace.selection 𝒰 h𝒰
  exact ⟨𝒱, fun n ↦ ⟨(h𝒱 n).1, (h𝒱 n).2.finite⟩, hB⟩

end PiBase
