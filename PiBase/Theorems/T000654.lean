module

public import Mathlib
public import PiBase.Properties.ParaLindelofSpace

/-!
# T000654: Lindelöf ⇒ Para-Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Lindelöf ⇒ Para-Lindelöf -/
@[pibase topology T000654]
theorem paraLindelofSpace_of_lindelofSpace (X : Type*) [TopologicalSpace X] [LindelofSpace X] :
    ParaLindelofSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨r, hr, hcov⟩ := (isLindelof_univ (X := X)).elim_countable_subcover
    (fun U : 𝒰 ↦ (U : Set X)) (fun U ↦ h𝒰.1 U U.2)
    (by simpa [sUnion_eq_iUnion] using h𝒰.2.ge)
  refine ⟨(↑) '' r, ⟨?_, ?_⟩, ?_, fun x ↦ ⟨univ, univ_mem, ?_⟩⟩
  · rintro _ ⟨U, -, rfl⟩; exact h𝒰.1 U U.2
  · refine eq_univ_of_forall fun x ↦ ?_
    have := hcov (mem_univ x)
    simp only [mem_iUnion] at this
    obtain ⟨U, hU, hx⟩ := this
    exact ⟨U, ⟨U, hU, rfl⟩, hx⟩
  · rintro _ ⟨U, -, rfl⟩; exact ⟨U, U.2, subset_rfl⟩
  · exact (hr.image _).mono fun V hV ↦ hV.1

end PiBase
