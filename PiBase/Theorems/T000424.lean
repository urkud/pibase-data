module

public import Mathlib
public import PiBase.Lemmas.K1Hausdorff
public import PiBase.Properties.K1HausdorffSpace
public import PiBase.Properties.KCSpace

/-!
# T000424: $k_1$-Hausdorff ⇒ KC
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $k_1$-Hausdorff ⇒ KC -/
@[pibase topology T000424]
theorem kcSpace_of_k1HausdorffSpace (X : Type*) [TopologicalSpace X] [K1HausdorffSpace X] :
    KCSpace X := by
  refine ⟨fun K hK ↦ isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun x hx ↦ ?_⟩
  set L : Set X := insert x K
  have hT2 := K1HausdorffSpace.t2Space_of_isCompact (hK.insert x)
  have hKc : IsCompact (((↑) : L → X) ⁻¹' K) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 (subset_insert x K)]
    exact hK
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 hKc.isClosed.isOpen_compl
  have hxU : x ∈ U := by
    have : (⟨x, mem_insert x K⟩ : L) ∈ ((↑) : L → X) ⁻¹' U := by
      rw [hUeq]
      exact hx
    exact this
  refine mem_of_superset (hU.mem_nhds hxU) fun y hyU hyK ↦ ?_
  have : (⟨y, mem_insert_of_mem x hyK⟩ : L) ∈ ((↑) : L → X) ⁻¹' U := hyU
  rw [hUeq] at this
  exact this hyK

end PiBase
