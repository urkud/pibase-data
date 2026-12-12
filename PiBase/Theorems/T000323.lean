module

public import Mathlib
public import PiBase.Properties.KOmega1Space

/-!
# T000323: $k_{\omega,1}$-space ⇒ $k_1$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $k_{\omega,1}$-space ⇒ $k_1$-space -/
@[pibase topology T000323]
theorem compactlyCoherentSpace_of_kOmega1Space (X : Type*) [TopologicalSpace X] [KOmega1Space X] :
    CompactlyCoherentSpace X := by
  obtain ⟨K, -, hK, -, hcoh⟩ := KOmega1Space.exists_seq (X := X)
  exact ⟨hcoh.mono <| by rintro _ ⟨n, rfl⟩; exact hK n⟩

end PiBase
