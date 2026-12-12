module

public import Mathlib
public import PiBase.Properties.GDeltaSpace
public import PiBase.Properties.SemimetrizableSpace

/-!
# T000699: Semimetrizable ⇒ $G_\delta$ space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Semimetrizable ⇒ $G_\delta$ space -/
@[pibase topology T000699]
theorem gDeltaSpace_of_semimetrizableSpace (X : Type*) [TopologicalSpace X]
    [SemimetrizableSpace X] :
    GDeltaSpace X := by
  obtain ⟨d, hd0, hd, hsymm, hb⟩ := SemimetrizableSpace.exists_semimetric (X := X)
  refine ⟨fun F hF ↦ ?_⟩
  let U : ℕ → Set X := fun n ↦ ⋃ x ∈ F, interior {y | d x y < 1 / ((n : ℝ) + 1)}
  have hUo : ∀ n, IsOpen (U n) := fun n ↦ isOpen_biUnion fun _ _ ↦ isOpen_interior
  refine ⟨range U, ?_, countable_range _, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hUo n
  · apply Subset.antisymm
    · refine subset_sInter ?_
      rintro _ ⟨n, rfl⟩ x hx
      simp only [U, mem_iUnion]
      refine ⟨x, hx, ?_⟩
      rw [mem_interior_iff_mem_nhds]
      apply (hb x).mem_of_mem (i := 1 / ((n : ℝ) + 1)) (by positivity)
    · intro z hz
      rw [← hF.closure_eq, mem_closure_iff_nhds]
      intro W hW
      obtain ⟨ε, hε, hεW⟩ := (hb z).mem_iff.1 hW
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have := (mem_sInter.1 hz) (U n) ⟨n, rfl⟩
      simp only [U, mem_iUnion] at this
      obtain ⟨x, hxF, hx⟩ := this
      refine ⟨x, hεW ?_, hxF⟩
      have := interior_subset hx
      simp only [mem_ofPred_eq] at this ⊢
      rw [hsymm]
      exact this.trans hn

end PiBase
