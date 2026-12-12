module

public import Mathlib
public import PiBase.Properties.KOmega1Space
public import PiBase.Properties.KOmega3Space

/-!
# T000504: $k_{\omega,3}$-space ⇒ $k_{\omega,1}$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $k_{\omega,3}$-space ⇒ $k_{\omega,1}$-space -/
@[pibase topology T000504]
theorem kOmega1Space_of_kOmega3Space (X : Type*) [TopologicalSpace X] [KOmega3Space X] :
    KOmega1Space X := by
  obtain ⟨K, hm, hK, hc⟩ := KOmega3Space.exists_seq (X := X)
  exact ⟨K, hm, fun n ↦ (hK n).1, hc⟩

end PiBase
