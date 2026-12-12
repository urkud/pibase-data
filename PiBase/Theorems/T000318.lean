module

public import Mathlib
public import PiBase.Properties.AnticompactSpace
public import PiBase.Properties.K1HausdorffSpace

/-!
# T000318: Anticompact ∧ $T_1$ ⇒ $k_1$-Hausdorff
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Anticompact ∧ $T_1$ ⇒ $k_1$-Hausdorff -/
@[pibase topology T000318]
theorem k1HausdorffSpace_of_anticompactSpace_of_t1Space (X : Type*) [TopologicalSpace X]
    [AnticompactSpace X] [T1Space X] :
    K1HausdorffSpace X := by
  refine ⟨fun K hK ↦ ?_⟩
  have hfin : K.Finite := ((AnticompactSpace.finite_of_isCompact _ (hK.image continuous_fst)).prod
    (AnticompactSpace.finite_of_isCompact _ (hK.image continuous_snd))).subset
    fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  have : Finite K := hfin.to_subtype
  exact (Set.toFinite _).isClosed

end PiBase
