module

public import Mathlib
public import PiBase.Lemmas.K1Hausdorff
public import PiBase.Properties.K1HausdorffSpace
public import PiBase.Properties.K3Space

/-!
# T000060: $k_1$-space ∧ $k_1$-Hausdorff ⇒ $k_3$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $k_1$-space ∧ $k_1$-Hausdorff ⇒ $k_3$-space

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T60/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000060]
theorem k3Space_of_compactlyCoherentSpace_of_k1HausdorffSpace (X : Type*) [TopologicalSpace X]
    [CompactlyCoherentSpace X] [K1HausdorffSpace X] :
    K3Space X := by
  have h : {K : Set X | IsCompact K ∧ T2Space K} = {K | IsCompact K} := by
    ext K
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, K1HausdorffSpace.t2Space_of_isCompact h⟩⟩
  exact ⟨h ▸ CompactlyCoherentSpace.isCoherentWith⟩

end PiBase
