module

public import Mathlib
public import PiBase.Properties.OmegaLindelofSpace
public import PiBase.Properties.OmegaMengerSpace

/-!
# T000356: $\omega$-Menger ⇒ $\omega$-Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\omega$-Menger ⇒ $\omega$-Lindelöf -/
@[pibase topology T000356]
theorem omegaLindelofSpace_of_omegaMengerSpace (X : Type*) [TopologicalSpace X]
    [OmegaMengerSpace X] :
    OmegaLindelofSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒱, h𝒱, hB⟩ := OmegaMengerSpace.selection (fun _ ↦ 𝒰) fun _ ↦ h𝒰
  exact ⟨⋃ n, 𝒱 n, iUnion_subset fun n ↦ (h𝒱 n).1,
    countable_iUnion fun n ↦ (h𝒱 n).2.countable, hB⟩

end PiBase
