module

public import Mathlib
public import PiBase.Properties.AnticompactSpace
public import PiBase.Properties.KLindelofSpace
public import PiBase.Properties.OmegaLindelofSpace

/-!
# T000377: Anticompact ∧ $\omega$-Lindelöf ⇒ $k$-Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Anticompact ∧ $\omega$-Lindelöf ⇒ $k$-Lindelöf -/
@[pibase topology T000377]
theorem kLindelofSpace_of_anticompactSpace_of_omegaLindelofSpace (X : Type*) [TopologicalSpace X]
    [AnticompactSpace X] [OmegaLindelofSpace X] :
    KLindelofSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒱, h𝒱, hc, hω⟩ := OmegaLindelofSpace.exists_countable 𝒰
    ⟨h𝒰.1, h𝒰.2.1, fun F hF ↦ h𝒰.2.2 F hF.isCompact⟩
  exact ⟨𝒱, h𝒱, hc, hω.1, hω.2.1, fun K hK ↦
    hω.2.2 K (AnticompactSpace.finite_of_isCompact K hK)⟩

end PiBase
