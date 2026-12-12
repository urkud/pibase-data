module

public import Mathlib
public import PiBase.Properties.AnticompactSpace
public import PiBase.Properties.KRothbergerSpace
public import PiBase.Properties.OmegaRothbergerSpace

/-!
# T000380: Anticompact ∧ $\omega$-Rothberger ⇒ $k$-Rothberger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Anticompact ∧ $\omega$-Rothberger ⇒ $k$-Rothberger -/
@[pibase topology T000380]
theorem kRothbergerSpace_of_anticompactSpace_of_omegaRothbergerSpace (X : Type*)
    [TopologicalSpace X] [AnticompactSpace X] [OmegaRothbergerSpace X] :
    KRothbergerSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒱, h𝒱, hω⟩ := OmegaRothbergerSpace.selection 𝒰
    fun n ↦ ⟨(h𝒰 n).1, (h𝒰 n).2.1, fun F hF ↦ (h𝒰 n).2.2 F hF.isCompact⟩
  exact ⟨𝒱, h𝒱, hω.1, hω.2.1, fun K hK ↦
    hω.2.2 K (AnticompactSpace.finite_of_isCompact K hK)⟩

end PiBase
