module

public import Mathlib
public import PiBase.Properties.SemiregularSpace

/-!
# T000155: Regular ⇒ Semiregular
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Regular ⇒ Semiregular -/
@[pibase topology T000155]
theorem semiregularSpace_of_regularSpace (X : Type*) [TopologicalSpace X] [RegularSpace X] :
    SemiregularSpace X := by
  refine ⟨{V | ∃ s : Set X, V = interior (closure s)}, ?_, ?_⟩
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun a u hau hu ↦ ?_
    · rintro _ ⟨s, rfl⟩
      exact isOpen_interior
    obtain ⟨t, ht, htc, htu⟩ := exists_mem_nhds_isClosed_subset (hu.mem_nhds hau)
    refine ⟨interior (closure (interior t)), ⟨_, rfl⟩,
      isOpen_interior.subset_interior_closure (mem_interior_iff_mem_nhds.2 ht), ?_⟩
    calc interior (closure (interior t)) ⊆ interior (closure t) :=
          interior_mono (closure_mono interior_subset)
      _ = interior t := by rw [htc.closure_eq]
      _ ⊆ u := interior_subset.trans htu
  · rintro _ ⟨s, rfl⟩
    exact interior_closure_idem


end PiBase
