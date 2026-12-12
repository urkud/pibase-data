module

public import Mathlib
public import PiBase.Properties.SemiHausdorffSpace

/-!
# T000419: Semi-Hausdorff ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Semi-Hausdorff ⇒ $T_1$ -/
@[pibase topology T000419]
theorem t1Space_of_semiHausdorffSpace (X : Type*) [TopologicalSpace X] [SemiHausdorffSpace X] :
    T1Space X := by
  refine t1Space_iff_exists_open.2 fun x y hxy ↦ ?_
  obtain ⟨U, hU, -, hx, hy⟩ := SemiHausdorffSpace.exists_regularOpen x y hxy
  exact ⟨U, hU, hx, hy⟩

end PiBase
