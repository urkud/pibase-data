module

public import Mathlib
public import PiBase.Properties.AnticompactSpace
public import PiBase.Properties.KMengerSpace
public import PiBase.Properties.OmegaMengerSpace

/-!
# T000378: Anticompact ∧ $\omega$-Menger ⇒ $k$-Menger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Anticompact ∧ $\omega$-Menger ⇒ $k$-Menger -/
@[pibase topology T000378]
theorem kMengerSpace_of_anticompactSpace_of_omegaMengerSpace (X : Type*) [TopologicalSpace X]
    [AnticompactSpace X] [OmegaMengerSpace X] :
    KMengerSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒱, h𝒱, hω⟩ := OmegaMengerSpace.selection 𝒰
    fun n ↦ ⟨(h𝒰 n).1, (h𝒰 n).2.1, fun F hF ↦ (h𝒰 n).2.2 F hF.isCompact⟩
  exact ⟨𝒱, h𝒱, hω.1, hω.2.1, fun K hK ↦
    hω.2.2 K (AnticompactSpace.finite_of_isCompact K hK)⟩

end PiBase
