module

public import Mathlib
public import PiBase.Lemmas.Ordinal
public import PiBase.Properties.OrdinalSpace

/-!
# T000493: Countable ∧ Discrete ⇒ Ordinal space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable ∧ Discrete ⇒ Ordinal space -/
@[pibase topology T000493]
theorem ordinalSpace_of_countable_of_discreteTopology (X : Type*) [TopologicalSpace X]
    [Countable X] [DiscreteTopology X] :
    OrdinalSpace X := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat X
  let lo : LinearOrder X := LinearOrder.lift' f hf
  have hwf : WellFoundedLT X := InvImage.wf f wellFounded_lt
  refine ⟨lo, hwf, ⟨?_⟩⟩
  rw [DiscreteTopology.eq_bot (α := X)]
  let t : TopologicalSpace X := Preorder.topology X
  have : OrderTopology X := ⟨rfl⟩
  have hfin : ∀ x : X, (Iio x).Finite := fun x ↦
    ((finite_Iio (f x)).preimage hf.injOn).subset fun y hy ↦ hy
  have : DiscreteTopology X := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
    convert (isOpen_Iic_of_wellFoundedLT x).inter ((hfin x).isOpen_biInter
      fun y _ ↦ isOpen_Ioi (a := y)) using 1
    ext z
    simp only [mem_singleton_iff, mem_inter_iff, mem_Iic, mem_iInter, mem_Ioi, mem_Iio]
    refine ⟨by rintro rfl; exact ⟨le_rfl, fun _ h ↦ h⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    rcases h1.lt_or_eq with h1 | h1
    · exact absurd (h2 z h1) (lt_irrefl z)
    · exact h1
  exact (DiscreteTopology.eq_bot (α := X)).symm

end PiBase
