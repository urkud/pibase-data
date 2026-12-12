module

public import Mathlib
public import PiBase.Properties.CountableSetsDiscrete

/-!
# T000417: Separable ∧ Countable sets are discrete ⇒ Countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Separable ∧ Countable sets are discrete ⇒ Countable -/
@[pibase topology T000417]
theorem countable_of_separableSpace_of_countableSetsDiscrete (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [CountableSetsDiscrete X] :
    Countable X := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  suffices h : ∀ x, x ∈ D from countable_univ_iff.1 (hDc.mono fun x _ ↦ h x)
  intro x
  by_contra hx
  have hS := CountableSetsDiscrete.discreteTopology (insert x D) (hDc.insert x)
  have ho := isOpen_discrete ({⟨x, mem_insert x D⟩} : Set ↥(insert x D : Set X))
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 ho
  have hxU : (⟨x, mem_insert x D⟩ : ↥(insert x D : Set X)) ∈ Subtype.val ⁻¹' U := hUe ▸ rfl
  obtain ⟨d, hdU, hdD⟩ := hDd.inter_open_nonempty U hU ⟨x, hxU⟩
  have : (⟨d, mem_insert_of_mem x hdD⟩ : ↥(insert x D : Set X)) ∈ Subtype.val ⁻¹' U := hdU
  rw [hUe] at this
  have h2 : d = x := congrArg Subtype.val this
  exact hx (h2 ▸ hdD)

end PiBase
