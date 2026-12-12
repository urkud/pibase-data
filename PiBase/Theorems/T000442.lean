module

public import Mathlib
public import PiBase.Properties.KCSpace
public import PiBase.Properties.MetacompactSpace

/-!
# T000442: $\sigma$-compact ∧ KC ⇒ Metacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\sigma$-compact ∧ KC ⇒ Metacompact -/
@[pibase topology T000442]
theorem metacompactSpace_of_sigmaCompactSpace_of_kcSpace (X : Type*) [TopologicalSpace X]
    [SigmaCompactSpace X] [KCSpace X] :
    MetacompactSpace X := by
  classical
  refine ⟨fun 𝒰 ⟨h𝒰o, h𝒰c⟩ ↦ ?_⟩
  set K := compactCovering X
  set K' : ℕ → Set X := fun n ↦ ⋃ k < n, K k
  have hK' : ∀ n, IsClosed (K' n) := fun n ↦
    KCSpace.isClosed_of_isCompact _ <|
      (finite_lt_nat n).isCompact_biUnion fun k _ ↦ isCompact_compactCovering X k
  have hF : ∀ n, ∃ F ⊆ 𝒰, F.Finite ∧ K n ⊆ ⋃ U ∈ F, U := fun n ↦
    (isCompact_compactCovering X n).elim_finite_subcover_image h𝒰o
      (by rw [← sUnion_eq_biUnion, h𝒰c]; exact subset_univ _)
  choose F hF𝒰 hFf hKF using hF
  refine ⟨⋃ n, (fun U ↦ U \ K' n) '' F n, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [mem_iUnion, mem_image]
    rintro _ ⟨n, U, hU, rfl⟩
    exact (h𝒰o U (hF𝒰 n hU)).sdiff (hK' n)
  · refine eq_univ_of_forall fun x ↦ ?_
    have hex : ∃ n, x ∈ K n := by
      exact mem_iUnion.1 ((iUnion_compactCovering X).symm ▸ mem_univ x)
    set n := Nat.find hex
    obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.1 (hKF n (Nat.find_spec hex))
    refine ⟨U \ K' n, mem_iUnion.2 ⟨n, U, hU, rfl⟩, hxU, ?_⟩
    simp only [K', mem_iUnion, not_exists]
    exact fun k hk ↦ Nat.find_min hex hk
  · simp only [Refines, mem_iUnion, mem_image]
    rintro _ ⟨n, U, hU, rfl⟩
    exact ⟨U, hF𝒰 n hU, sdiff_subset⟩
  · intro x
    obtain ⟨m, hm⟩ : ∃ m, x ∈ K m := by
      exact mem_iUnion.1 ((iUnion_compactCovering X).symm ▸ mem_univ x)
    refine ((finite_le_nat m).biUnion fun n _ ↦ (hFf n).image (fun U ↦ U \ K' n)).subset ?_
    rintro _ ⟨hV, hxV⟩
    obtain ⟨n, U, hU, rfl⟩ := by simpa only [mem_iUnion, mem_image] using hV
    refine mem_iUnion₂.2 ⟨n, ?_, U, hU, rfl⟩
    by_contra hmn
    exact hxV.2 (mem_iUnion₂.2 ⟨m, not_le.1 hmn, hm⟩)

end PiBase
