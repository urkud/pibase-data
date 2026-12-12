module

public import Mathlib
public import PiBase.Properties.MetaLindelofSpace

/-!
# T000587: Lindelöf ⇒ Meta-Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Lindelöf ⇒ Meta-Lindelöf -/
@[pibase topology T000587]
theorem metaLindelofSpace_of_lindelofSpace (X : Type*) [TopologicalSpace X] [LindelofSpace X] :
    MetaLindelofSpace X := by
  refine ⟨fun 𝒰 h ↦ ?_⟩
  have hL : IsLindelof (univ : Set X) := isLindelof_univ
  obtain ⟨r, hr, hU⟩ := hL.elim_countable_subcover (fun U : 𝒰 ↦ (U : Set X))
    (fun U ↦ h.1 U U.2) (by rw [← sUnion_eq_iUnion, h.2])
  refine ⟨(↑) '' r, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨U, -, rfl⟩
    exact h.1 U U.2
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨U, hU'⟩ := mem_iUnion₂.1 (hU (mem_univ x))
    exact ⟨U, ⟨U, hU'.1, rfl⟩, hU'.2⟩
  · rintro _ ⟨U, -, rfl⟩
    exact ⟨U, U.2, subset_rfl⟩
  · intro x
    refine (hr.image (Subtype.val : 𝒰 → Set X)).mono ?_
    rintro V ⟨⟨U, hUr, rfl⟩, -⟩
    exact ⟨U, hUr, rfl⟩

end PiBase
