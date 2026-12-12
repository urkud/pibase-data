module

public import Mathlib
public import PiBase.Properties.HasClosedRetracts
public import PiBase.Properties.KCSpace

/-!
# T000312: $k_1$-space ∧ KC ⇒ Has closed retracts
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $k_1$-space ∧ KC ⇒ Has closed retracts -/
@[pibase topology T000312]
theorem hasClosedRetracts_of_compactlyCoherentSpace_of_kcSpace (X : Type*) [TopologicalSpace X]
    [CompactlyCoherentSpace X] [KCSpace X] :
    HasClosedRetracts X := by
  constructor
  rintro A ⟨r, hr, hra⟩
  rw [CompactlyCoherentSpace.isClosed_iff]
  intro K hK
  have hKc := KCSpace.isClosed_of_isCompact K hK
  set r' : X → X := fun x ↦ r x
  have hr' : Continuous r' := continuous_subtypeVal.comp hr
  have hL : IsCompact (r' ⁻¹' K ∩ K) := hK.of_isClosed_subset ((hKc.preimage hr').inter hKc)
    inter_subset_right
  have heq : r' '' (r' ⁻¹' K ∩ K) = K ∩ A := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx1, -⟩, rfl⟩
      exact ⟨hx1, (r x).2⟩
    · rintro ⟨hyK, hyA⟩
      have : r' y = y := by simp [r', hra ⟨y, hyA⟩]
      exact ⟨y, ⟨by simpa [this] using hyK, hyK⟩, this⟩
  have hc : IsClosed (K ∩ A) := KCSpace.isClosed_of_isCompact _ (heq ▸ hL.image hr')
  convert hc.preimage continuous_subtypeVal using 1
  ext x
  simp

end PiBase
