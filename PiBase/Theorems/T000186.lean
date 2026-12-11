module

public import Mathlib
public import PiBase.Properties.CountablyTightSpace
public import PiBase.Properties.LocallyCountableSpace

/-!
# T000186: Locally countable ⇒ Countably tight
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally countable ⇒ Countably tight -/
@[pibase topology T000186]
theorem countablyTightSpace_of_locallyCountableSpace (X : Type*) [TopologicalSpace X]
    [LocallyCountableSpace X] :
    CountablyTightSpace X := by
  refine ⟨fun A p hp ↦ ?_⟩
  obtain ⟨U, ⟨hUo, hUc⟩, hpU, -⟩ :=
    (LocallyCountableSpace.isTopologicalBasis (X := X)).exists_subset_of_mem_open
      (mem_univ p) isOpen_univ
  refine ⟨A ∩ U, inter_subset_left, hUc.mono inter_subset_right, ?_⟩
  rw [inter_comm]
  exact hUo.inter_closure ⟨hpU, hp⟩ |> closure_mono subset_rfl

end PiBase
