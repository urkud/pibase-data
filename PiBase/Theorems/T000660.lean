module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace

/-!
# T000660: Almost discrete ∧ Noetherian ⇒ Finite
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ∧ Noetherian ⇒ Finite -/
@[pibase topology T000660]
theorem finite_of_almostDiscreteSpace_of_noetherianSpace (X : Type*) [TopologicalSpace X]
    [AlmostDiscreteSpace X] [TopologicalSpace.NoetherianSpace X] :
    Finite X := by
  obtain ⟨p, -, hp⟩ := AlmostDiscreteSpace.exists_point (X := X)
  have hS : IsCompact ({p}ᶜ : Set X) := NoetherianSpace.isCompact _
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun x : ({p}ᶜ : Set X) ↦ ({x.1} : Set X))
    (fun x ↦ hp x.1 x.2) (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, rfl⟩)
  have hfin : ({p}ᶜ : Set X).Finite := by
    refine (t.finite_toSet.image fun x : ({p}ᶜ : Set X) ↦ x.1).subset fun x hx ↦ ?_
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨i, hi, (mem_singleton_iff.1 hxi).symm⟩
  have : (Set.univ : Set X).Finite :=
    (hfin.insert p).subset fun x _ ↦ by by_cases h : x = p <;> simp [h]
  exact Set.finite_univ_iff.1 this

end PiBase
