module

public import Mathlib
public import PiBase.Properties.OmegaMengerSpace
public import PiBase.Properties.OmegaRothbergerSpace

/-!
# T000359: $\omega$-Rothberger ⇒ $\omega$-Menger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\omega$-Rothberger ⇒ $\omega$-Menger -/
@[pibase topology T000359]
theorem omegaMengerSpace_of_omegaRothbergerSpace (X : Type*) [TopologicalSpace X]
    [OmegaRothbergerSpace X] :
    OmegaMengerSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒱, h𝒱, hB⟩ := OmegaRothbergerSpace.selection 𝒰 h𝒰
  exact ⟨𝒱, fun n ↦ ⟨(h𝒱 n).1, (h𝒱 n).2.finite⟩, hB⟩

end PiBase
