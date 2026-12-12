module

public import Mathlib
public import PiBase.Properties.ScatteredSpace

/-!
# T000263: Hereditarily Lindelöf ∧ Scattered ⇒ Countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily Lindelöf ∧ Scattered ⇒ Countable -/
@[pibase topology T000263]
theorem countable_of_hereditarilyLindelofSpace_of_scatteredSpace (X : Type*) [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [ScatteredSpace X] :
    Countable X := by
  let ι := {V : Set X // IsOpen V ∧ V.Countable}
  obtain ⟨t, htc, ht⟩ := eq_open_union_countable (fun V : ι => V.1) (fun V => V.2.1)
  have hUc : (⋃ V : ι, V.1).Countable := by
    rw [← ht]
    exact htc.biUnion fun V _ => V.2.2
  by_contra hX
  have hne : (⋃ V : ι, V.1)ᶜ.Nonempty := by
    rw [nonempty_compl]
    rintro h
    exact hX ((Equiv.Set.univ X).countable_iff.1 (h ▸ hUc).to_subtype)
  obtain ⟨x, hx, W, hWo, hW⟩ := ScatteredSpace.exists_isolated _ hne
  have hWc : W.Countable := by
    refine (hUc.union (countable_singleton x)).mono fun y hy => ?_
    by_cases hyU : y ∈ ⋃ V : ι, V.1
    · exact Or.inl hyU
    · exact Or.inr (hW ▸ ⟨hy, hyU⟩)
  exact hx (mem_iUnion.2 ⟨⟨W, hWo, hWc⟩, (hW.symm ▸ mem_singleton x : x ∈ W ∩ _).1⟩)

end PiBase
