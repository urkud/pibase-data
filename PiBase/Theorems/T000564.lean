module

public import Mathlib
public import PiBase.Properties.LocallyCountableSpace
public import PiBase.Properties.LocallyFiniteSpace

/-!
# T000564: Locally finite ⇒ Locally countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally finite ⇒ Locally countable -/
@[pibase topology T000564]
theorem locallyCountableSpace_of_locallyFiniteSpace (X : Type*) [TopologicalSpace X]
    [LocallyFiniteSpace X] :
    LocallyCountableSpace X := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun U hU => hU.1) ?_⟩
  intro x u hxu hu
  obtain ⟨U, hU, hUf⟩ := LocallyFiniteSpace.exists_finite x
  refine ⟨interior U ∩ u, ⟨isOpen_interior.inter hu, ?_⟩, ⟨mem_interior_iff_mem_nhds.2 hU, hxu⟩,
    inter_subset_right⟩
  exact (hUf.subset (inter_subset_left.trans interior_subset)).countable

end PiBase
