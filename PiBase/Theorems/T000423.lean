module

public import Mathlib
public import PiBase.Lemmas.K1Hausdorff
public import PiBase.Properties.K1HausdorffSpace

/-!
# T000423: Weakly locally compact ∧ $k_1$-Hausdorff ⇒ $T_2$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Weakly locally compact ∧ $k_1$-Hausdorff ⇒ $T_2$ -/
@[pibase topology T000423]
theorem t2Space_of_weaklyLocallyCompactSpace_of_k1HausdorffSpace (X : Type*) [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [K1HausdorffSpace X] :
    T2Space X := by
  refine t2_iff_nhds.2 fun {x y} hxy ↦ ?_
  obtain ⟨Kx, hKx, hKxn⟩ := exists_compact_mem_nhds x
  obtain ⟨Ky, hKy, hKyn⟩ := exists_compact_mem_nhds y
  set K := Kx ∪ Ky
  have hT2 := K1HausdorffSpace.t2Space_of_isCompact (hKx.union hKy)
  have hxK : x ∈ K := Or.inl (mem_of_mem_nhds hKxn)
  have hyK : y ∈ K := Or.inr (mem_of_mem_nhds hKyn)
  have hx : map ((↑) : K → X) (𝓝 ⟨x, hxK⟩) = 𝓝 x := by
    rw [map_nhds_subtypeVal, nhdsWithin_eq_nhds]
    exact mem_of_superset hKxn subset_union_left
  have hy : map ((↑) : K → X) (𝓝 ⟨y, hyK⟩) = 𝓝 y := by
    rw [map_nhds_subtypeVal, nhdsWithin_eq_nhds]
    exact mem_of_superset hKyn subset_union_right
  rw [← hx, ← hy, ← Filter.map_inf Subtype.val_injective, Filter.map_neBot_iff] at hxy
  exact congrArg Subtype.val (t2_iff_nhds.1 hT2 hxy)

end PiBase
