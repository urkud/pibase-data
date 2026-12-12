module

public import Mathlib
public import PiBase.Properties.HasCofiniteTopology
public import PiBase.Lemmas.Cofinite
public import PiBase.Properties.WSpace

/-!
# T000798: Has a cofinite topology ⇒ W-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a cofinite topology ⇒ W-space -/
@[pibase topology T000798]
theorem wSpace_of_hasCofiniteTopology (X : Type*) [TopologicalSpace X] [HasCofiniteTopology X] :
    WSpace X := by
  classical
  refine ⟨fun x => ⟨fun n h => insert x (range h)ᶜ, fun n h => ?_, fun y hy => ?_⟩⟩
  · refine IsOpen.mem_nhds ?_ (mem_insert _ _)
    rw [HasCofiniteTopology.isOpen_iff']
    refine Or.inr ?_
    have : (insert x (range h)ᶜ)ᶜ ⊆ range h := by
      intro z hz
      by_contra hzr
      exact hz (mem_insert_of_mem _ hzr)
    exact (finite_range h).subset this
  · rw [tendsto_def]
    intro U hU
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
    have hVc : Vᶜ.Finite := by
      rcases HasCofiniteTopology.isOpen_iff'.1 hVo with h | h
      · simp [h] at hxV
      · exact h
    have key : ∀ m n, m < n → y m = y n → y n = x := by
      intro m n hmn h
      have := hy n
      rcases this with h1 | h1
      · exact h1
      · exact absurd ⟨⟨m, hmn⟩, h⟩ h1
    have hinj : Set.InjOn y (y ⁻¹' Vᶜ) := by
      intro m hm n hn hmn
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hm (by rw [hmn, key m n h hmn]; exact hxV)
      · exact hn (by rw [← hmn, key n m h hmn.symm]; exact hxV)
    have hfin : (y ⁻¹' Vᶜ).Finite := hVc.preimage hinj
    have : y ⁻¹' V ∈ (cofinite : Filter ℕ) := by
      rw [mem_cofinite, ← preimage_compl]
      exact hfin
    rw [Nat.cofinite_eq_atTop] at this
    exact mem_of_superset this (preimage_mono hVU)

end PiBase
