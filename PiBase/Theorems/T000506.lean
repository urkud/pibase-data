module

public import Mathlib
public import PiBase.Properties.K3Space
public import PiBase.Properties.KOmega3Space

/-!
# T000506: $k_{\omega,3}$-space ⇒ $k_3$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $k_{\omega,3}$-space ⇒ $k_3$-space -/
@[pibase topology T000506]
theorem k3Space_of_kOmega3Space (X : Type*) [TopologicalSpace X] [KOmega3Space X] :
    K3Space X := by
  obtain ⟨K, -, hK, hc⟩ := KOmega3Space.exists_seq (X := X)
  exact ⟨hc.2.mono (by rintro _ ⟨n, rfl⟩; exact hK n)⟩

end PiBase
