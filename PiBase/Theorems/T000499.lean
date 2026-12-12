module

public import Mathlib
public import PiBase.Lemmas.Lindelof
public import PiBase.Properties.LocallyCountableSpace

/-!
# T000499: Locally countable ∧ Lindelöf ⇒ Countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally countable ∧ Lindelöf ⇒ Countable -/
@[pibase topology T000499]
theorem countable_of_locallyCountableSpace_of_lindelofSpace (X : Type*) [TopologicalSpace X]
    [LocallyCountableSpace X] [LindelofSpace X] :
    Countable X := by
  rw [← countable_univ_iff]
  refine IsLindelof.countable_of_countable_nhds isLindelof_univ fun x _ ↦ ?_
  obtain ⟨U, ⟨hU, hUc⟩, hxU, -⟩ :=
    LocallyCountableSpace.isTopologicalBasis.exists_subset_of_mem_open (mem_univ x) isOpen_univ
  exact ⟨U, hU.mem_nhds hxU, hUc⟩

end PiBase
