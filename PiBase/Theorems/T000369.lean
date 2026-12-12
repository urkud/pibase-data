module

public import Mathlib
public import PiBase.Properties.KLindelofSpace
public import PiBase.Properties.KMengerSpace

/-!
# T000369: $k$-Menger ⇒ $k$-Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $k$-Menger ⇒ $k$-Lindelöf -/
@[pibase topology T000369]
theorem kLindelofSpace_of_kMengerSpace (X : Type*) [TopologicalSpace X] [KMengerSpace X] :
    KLindelofSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒱, h𝒱, hB⟩ := KMengerSpace.selection (fun _ ↦ 𝒰) fun _ ↦ h𝒰
  exact ⟨⋃ n, 𝒱 n, iUnion_subset fun n ↦ (h𝒱 n).1,
    countable_iUnion fun n ↦ (h𝒱 n).2.countable, hB⟩

end PiBase
