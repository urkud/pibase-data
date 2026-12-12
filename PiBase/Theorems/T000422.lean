module

public import Mathlib
public import PiBase.Properties.SemiHausdorffSpace

/-!
# T000422: Semi-Hausdorff ∧ Has multiple points ⇒ ¬Hyperconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Semi-Hausdorff ∧ Has multiple points ⇒ ¬Hyperconnected -/
@[pibase topology T000422]
theorem not_preirreducibleSpace_of_semiHausdorffSpace_of_nontrivial (X : Type*)
    [TopologicalSpace X] [SemiHausdorffSpace X] [Nontrivial X] :
    ¬PreirreducibleSpace X := by
  intro hX
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, hU, hreg, hx, hy⟩ := SemiHausdorffSpace.exists_regularOpen x y hxy
  have hd : Dense U := hU.dense ⟨x, hx⟩
  rw [hd.closure_eq, interior_univ] at hreg
  exact hy (hreg ▸ mem_univ y)

end PiBase
