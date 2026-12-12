module

public import Mathlib
public import PiBase.Properties.CountableSetsDiscrete
public import PiBase.Properties.CountablyTightSpace

/-!
# T000418: Countably tight ∧ Countable sets are discrete ⇒ Discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countably tight ∧ Countable sets are discrete ⇒ Discrete -/
@[pibase topology T000418]
theorem discreteTopology_of_countablyTightSpace_of_countableSetsDiscrete (X : Type*)
    [TopologicalSpace X] [CountablyTightSpace X] [CountableSetsDiscrete X] :
    DiscreteTopology X := by
  refine discreteTopology_iff_forall_isClosed.2 fun A ↦ closure_subset_iff_isClosed.1 ?_
  intro p hp
  obtain ⟨D, hDA, hDc, hpD⟩ := CountablyTightSpace.exists_countable A p hp
  have hS := CountableSetsDiscrete.discreteTopology (insert p D) (hDc.insert p)
  have ho := isOpen_discrete ({⟨p, mem_insert p D⟩} : Set ↥(insert p D : Set X))
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 ho
  have hpU : (⟨p, mem_insert p D⟩ : ↥(insert p D : Set X)) ∈ Subtype.val ⁻¹' U := hUe ▸ rfl
  obtain ⟨d, hdU, hdD⟩ := mem_closure_iff.1 hpD U hU hpU
  have : (⟨d, mem_insert_of_mem p hdD⟩ : ↥(insert p D : Set X)) ∈ Subtype.val ⁻¹' U := hdU
  rw [hUe] at this
  have h2 : d = p := congrArg Subtype.val this
  exact hDA (h2 ▸ hdD)

end PiBase
