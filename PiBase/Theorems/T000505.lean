module

public import Mathlib
public import PiBase.Lemmas.K1Hausdorff
public import PiBase.Properties.K1HausdorffSpace
public import PiBase.Properties.KOmega1Space
public import PiBase.Properties.KOmega3Space

/-!
# T000505: $k_{\omega,1}$-space ∧ $k_1$-Hausdorff ⇒ $k_{\omega,3}$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $k_{\omega,1}$-space ∧ $k_1$-Hausdorff ⇒ $k_{\omega,3}$-space -/
@[pibase topology T000505]
theorem kOmega3Space_of_kOmega1Space_of_k1HausdorffSpace (X : Type*) [TopologicalSpace X]
    [KOmega1Space X] [K1HausdorffSpace X] :
    KOmega3Space X := by
  obtain ⟨K, hm, hK, hc⟩ := KOmega1Space.exists_seq (X := X)
  exact ⟨K, hm, fun n ↦ ⟨hK n, K1HausdorffSpace.t2Space_of_isCompact (hK n)⟩, hc⟩

end PiBase
