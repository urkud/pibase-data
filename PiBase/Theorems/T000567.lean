module

public import Mathlib
public import PiBase.Lemmas.HereditarilyConnected
public import PiBase.Properties.HereditarilyConnectedSpace
public import PiBase.Properties.LocallyFiniteSpace

/-!
# T000567: Hereditarily connected ∧ Locally finite ⇒ Countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily connected ∧ Locally finite ⇒ Countable -/
@[pibase topology T000567]
theorem countable_of_hereditarilyConnectedSpace_of_locallyFiniteSpace (X : Type*)
    [TopologicalSpace X] [HereditarilyConnectedSpace X] [LocallyFiniteSpace X] :
    Countable X := by
  have h1 : ∀ x : X, ∃ V, IsOpen V ∧ x ∈ V ∧ V.Finite := fun x => by
    obtain ⟨U, hU, hUf⟩ := LocallyFiniteSpace.exists_finite x
    exact ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU,
      hUf.subset interior_subset⟩
  choose V hVo hxV hVf using h1
  have hcount : (range V).Countable := by
    refine (mapsTo_univ Set.ncard (range V)).countable_of_injOn ?_ countable_univ
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rcases HereditarilyConnectedSpace.isOpen_total (hVo x) (hVo y) with hxy | hxy
    · exact Set.eq_of_subset_of_ncard_le hxy h.ge (hVf y)
    · exact (Set.eq_of_subset_of_ncard_le hxy h.le (hVf x)).symm
  have : (univ : Set X) ⊆ ⋃₀ (range V) := fun x _ => ⟨V x, ⟨x, rfl⟩, hxV x⟩
  refine countable_univ_iff.1 ((hcount.sUnion ?_).mono this)
  rintro _ ⟨x, rfl⟩
  exact (hVf x).countable

end PiBase
