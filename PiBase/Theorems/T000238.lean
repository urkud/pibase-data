module

public import Mathlib
public import PiBase.Properties.LocallyCountableSpace

/-!
# T000238: Countable ⇒ Locally countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable ⇒ Locally countable -/
@[pibase topology T000238]
theorem locallyCountableSpace_of_countable (X : Type*) [TopologicalSpace X] [Countable X] :
    LocallyCountableSpace X := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun U hU ↦ hU.1) fun x U hx hU ↦ ?_⟩
  exact ⟨U, ⟨hU, U.to_countable⟩, hx, subset_rfl⟩

end PiBase
