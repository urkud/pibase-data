module

public import Mathlib
public import PiBase.Properties.HasIsolatedPoint
public import PiBase.Properties.LocallyNEuclideanHalfSpace

/-!
# T000438: Locally an $n$-Euclidean half-space ∧ Has an isolated point ⇒ Discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally an $n$-Euclidean half-space ∧ Has an isolated point ⇒ Discrete -/
@[pibase topology T000438]
theorem discreteTopology_of_locallyNEuclideanHalfSpace_of_hasIsolatedPoint (X : Type*)
    [TopologicalSpace X] [LocallyNEuclideanHalfSpace X] [HasIsolatedPoint X] :
    DiscreteTopology X := by
  obtain ⟨n, hn⟩ := LocallyNEuclideanHalfSpace.exists_dim (X := X)
  obtain ⟨x, hx⟩ := HasIsolatedPoint.exists_isOpen (X := X)
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine discreteTopology_iff_singleton_mem_nhds.2 fun y ↦ ?_
    obtain ⟨U, V, hU, -, ⟨e⟩⟩ := hn y
    refine mem_of_superset hU fun z hz ↦ ?_
    have : (⟨z, hz⟩ : U) = ⟨y, mem_of_mem_nhds hU⟩ :=
      e.injective (Subtype.ext (Subtype.ext (Subsingleton.elim _ _)))
    exact congrArg Subtype.val this
  · exfalso
    obtain ⟨U, V, hU, hV, ⟨e⟩⟩ := hn x
    have hxU : x ∈ U := mem_of_mem_nhds hU
    have h1 : IsOpen ({⟨x, hxU⟩} : Set U) := by
      convert hx.preimage continuous_subtypeVal using 1
      ext ⟨z, hz⟩
      simp [Subtype.ext_iff]
    have h2 : IsOpen ({(e ⟨x, hxU⟩).1} : Set (halfSpace n)) := by
      have := hV.isOpenMap_subtypeVal _ (e.isOpenMap _ h1)
      simpa [image_singleton] using this
    set v : halfSpace n := (e ⟨x, hxU⟩).1
    set i : Fin n := ⟨n - 1, by omega⟩
    have hmem : ∀ k : ℕ,
        (v : Fin n → ℝ) + (1 / ((k : ℝ) + 1)) • Pi.single i 1 ∈ halfSpace n := by
      intro k j _
      have := v.2 j ‹_›
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> positivity
    let w : ℕ → halfSpace n := fun k ↦ ⟨_, hmem k⟩
    have hw : Tendsto w atTop (𝓝 v) := by
      refine tendsto_subtype_rng.2 ?_
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
        (Pi.single i (1 : ℝ) : Fin n → ℝ)).const_add (v : Fin n → ℝ)
      simpa [w] using this
    obtain ⟨k, hk⟩ := (hw.eventually (h2.mem_nhds rfl)).exists
    have := congrFun (congrArg Subtype.val hk) i
    simp [w] at this
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

end PiBase
