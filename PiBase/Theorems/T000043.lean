module

public import Mathlib
public import PiBase.Properties.ScatteredSpace

/-!
# T000043: $T_1$ ∧ Scattered ⇒ Totally disconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_1$ ∧ Scattered ⇒ Totally disconnected -/
@[pibase topology T000043]
theorem totallyDisconnectedSpace_of_t1Space_of_scatteredSpace (X : Type*) [TopologicalSpace X]
    [T1Space X] [ScatteredSpace X] :
    TotallyDisconnectedSpace X := by
  refine ⟨fun t _ ht ↦ ?_⟩
  rcases t.eq_empty_or_nonempty with rfl | hne
  · exact subsingleton_empty
  obtain ⟨x, hxt, U, hU, hUt⟩ := ScatteredSpace.exists_isolated t hne
  have hxU : x ∈ U := (hUt.ge rfl).1
  refine (subsingleton_singleton (a := x)).anti fun y hy ↦ ?_
  by_contra hyx
  have hcov : t ⊆ U ∪ {x}ᶜ := fun w _ ↦ by
    by_cases hw : w = x
    · exact .inl (hw ▸ hxU)
    · exact .inr hw
  obtain ⟨z, hzt, hzU, hzx⟩ := ht U {x}ᶜ hU isOpen_compl_singleton hcov ⟨x, hxt, hxU⟩ ⟨y, hy, hyx⟩
  exact hzx (hUt.le ⟨hzU, hzt⟩)

end PiBase
