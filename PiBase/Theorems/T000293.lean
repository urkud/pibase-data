module

public import Mathlib
public import PiBase.Properties.AnticompactSpace
public import PiBase.Properties.LocallyFiniteSpace

/-!
# T000293: Locally finite ⇒ Anticompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally finite ⇒ Anticompact -/
@[pibase topology T000293]
theorem anticompactSpace_of_locallyFiniteSpace (X : Type*) [TopologicalSpace X]
    [LocallyFiniteSpace X] :
    AnticompactSpace X := by
  constructor
  intro K hK
  have : ∀ x ∈ K, ∃ U, IsOpen U ∧ x ∈ U ∧ U.Finite := fun x _ ↦ by
    obtain ⟨U, hU, hf⟩ := LocallyFiniteSpace.exists_finite x
    exact ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU,
      hf.subset interior_subset⟩
  choose U hUo hxU hUf using this
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx ↦ U x hx)
    (fun x hx ↦ (hUo x hx).mem_nhds (hxU x hx))
  exact (t.finite_toSet.biUnion fun x _ ↦ hUf x.1 x.2).subset ht


end PiBase
