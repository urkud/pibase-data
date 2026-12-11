module

public import Mathlib
public import PiBase.Properties.LocallyHausdorffSpace

/-!
# T000195: Locally Hausdorff ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally Hausdorff ⇒ $T_1$ -/
@[pibase topology T000195]
theorem t1Space_of_locallyHausdorffSpace (X : Type*) [TopologicalSpace X]
    [LocallyHausdorffSpace X] :
    T1Space X := by
  refine t1Space_iff_specializes_imp_eq.2 fun x y hxy ↦ ?_
  obtain ⟨N, hN, hT2⟩ := LocallyHausdorffSpace.exists_nhds y
  have hx : x ∈ N := mem_of_mem_nhds (hxy hN)
  have : (⟨x, hx⟩ : N) ⤳ ⟨y, mem_of_mem_nhds hN⟩ :=
    Topology.IsInducing.subtypeVal.specializes_iff.1 hxy
  exact congrArg Subtype.val this.eq


end PiBase
