module

public import Mathlib
public import PiBase.Properties.CardinalityGeThree
public import PiBase.Properties.HasDispersionPoint

/-!
# T000429: Connected ∧ ¬Cardinality $\geq 3$ ∧ ¬Empty ⇒ Has a dispersion point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Connected ∧ ¬Cardinality $\geq 3$ ∧ ¬Empty ⇒ Has a dispersion point -/
@[pibase topology T000429]
theorem hasDispersionPoint_of_preconnectedSpace_of_not_cardinalityGeThree_of_not_isEmpty
    (X : Type*) [TopologicalSpace X] [PreconnectedSpace X] (h : ¬CardinalityGeThree X)
    (h1 : ¬IsEmpty X) :
    HasDispersionPoint X := by
  obtain ⟨p⟩ := not_isEmpty_iff.1 h1
  refine { toPreconnectedSpace := ‹_›, exists_dispersionPoint := ⟨p, ?_⟩ }
  have : Subsingleton ({p}ᶜ : Set X) := by
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩
    by_contra hab
    simp only [mem_compl_iff, mem_singleton_iff] at ha hb
    refine h ⟨?_⟩
    have hinj : Function.Injective ![p, a, b] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        first
        | exact ha hij | exact ha hij.symm | exact hb hij | exact hb hij.symm
        | exact hab hij | exact hab hij.symm
    simpa using Cardinal.lift_mk_le_lift_mk_of_injective hinj
  infer_instance

end PiBase
