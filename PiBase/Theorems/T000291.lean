module

public import Mathlib
public import PiBase.Properties.AnticompactSpace
public import PiBase.Properties.HemicompactSpace

/-!
# T000291: Anticompact ∧ Countable ⇒ Hemicompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Anticompact ∧ Countable ⇒ Hemicompact -/
@[pibase topology T000291]
theorem hemicompactSpace_of_anticompactSpace_of_countable (X : Type*) [TopologicalSpace X]
    [AnticompactSpace X] [Countable X] :
    HemicompactSpace X := by
  obtain ⟨K, hK⟩ := (countable_ofPred_finite_subset (countable_univ (α := X))).exists_eq_range
    ⟨∅, finite_empty, empty_subset _⟩
  refine ⟨⟨K, fun n => ?_, fun C hC => ?_⟩⟩
  · have : K n ∈ range K := mem_range_self n
    rw [← hK] at this
    exact this.1.isCompact
  · have : C ∈ range K := hK ▸ ⟨AnticompactSpace.finite_of_isCompact C hC, subset_univ C⟩
    obtain ⟨n, hn⟩ := this
    exact ⟨n, hn.ge⟩

end PiBase
