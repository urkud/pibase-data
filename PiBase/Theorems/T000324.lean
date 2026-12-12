module

public import Mathlib
public import PiBase.Properties.K3Space

/-!
# T000324: $k_3$-space ⇒ $k_2$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $k_3$-space ⇒ $k_2$-space -/
@[pibase topology T000324]
theorem compactlyGeneratedSpace_of_k3Space (X : Type*) [TopologicalSpace X] [K3Space X] :
    CompactlyGeneratedSpace X := by
  refine compactlyGeneratedSpace_of_isOpen fun s hs ↦
    (K3Space.isCoherentWith (X := X)).isOpen_iff.2 fun K ⟨hK, hT2⟩ ↦ ?_
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact hs K Subtype.val continuous_subtypeVal

end PiBase
