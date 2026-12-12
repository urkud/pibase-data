module

public import Mathlib
public import PiBase.Properties.SemiHausdorffSpace
public import PiBase.Properties.SemiregularSpace

/-!
# T000421: $T_1$ ∧ Semiregular ⇒ Semi-Hausdorff
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_1$ ∧ Semiregular ⇒ Semi-Hausdorff -/
@[pibase topology T000421]
theorem semiHausdorffSpace_of_t1Space_of_semiregularSpace (X : Type*) [TopologicalSpace X]
    [T1Space X] [SemiregularSpace X] :
    SemiHausdorffSpace X := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨B, hB, hreg⟩ := SemiregularSpace.exists_basis (X := X)
  obtain ⟨O, hOB, hxO, hOy⟩ := hB.exists_subset_of_mem_open (a := x) (u := {y}ᶜ) hxy
    isOpen_compl_singleton
  exact ⟨O, hB.isOpen hOB, hreg O hOB, hxO, fun h ↦ hOy h rfl⟩

end PiBase
