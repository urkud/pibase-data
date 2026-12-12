module

public import Mathlib
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.CardinalityGeFour

/-!
# T000433: Connected ∧ ¬Cardinality $\geq 4$ ⇒ Biconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Connected ∧ ¬Cardinality $\geq 4$ ⇒ Biconnected -/
@[pibase topology T000433]
theorem biconnectedSpace_of_preconnectedSpace_of_not_cardinalityGeFour (X : Type*)
    [TopologicalSpace X] [PreconnectedSpace X] (h : ¬CardinalityGeFour X) :
    BiconnectedSpace X := by
  refine { toPreconnectedSpace := ‹_›, not_partition := fun A B hAB hU _ _ hA hB ↦ h ⟨?_⟩ }
  obtain ⟨a, ha, a', ha', haa⟩ := hA
  obtain ⟨b, hb, b', hb', hbb⟩ := hB
  have hne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy hxy ↦
    hAB.ne_of_mem hx hy hxy
  have hinj : Function.Injective ![a, a', b, b'] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first
      | exact haa hij | exact haa hij.symm | exact hbb hij | exact hbb hij.symm
      | exact hne _ ‹_› _ ‹_› hij | exact hne _ ‹_› _ ‹_› hij.symm
  simpa using Cardinal.lift_mk_le_lift_mk_of_injective hinj

end PiBase
