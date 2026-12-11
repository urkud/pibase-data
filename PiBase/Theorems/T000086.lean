module

public import Mathlib
public import PiBase.Properties.FunctionallyHausdorffSpace

/-!
# T000086: Functionally Hausdorff ⇒ $T_{2 \frac{1}{2}}$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Functionally Hausdorff ⇒ $T_{2 \frac{1}{2}}$ -/
@[pibase topology T000086]
theorem t25Space_of_functionallyHausdorffSpace (X : Type*) [TopologicalSpace X]
    [FunctionallyHausdorffSpace X] :
    T25Space X := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨f, hx, hy⟩ := FunctionallyHausdorffSpace.exists_continuousMap x y hxy
  have : f x ≠ f y := by simp [hx, hy]
  exact (tendsto_lift'_closure_nhds f.continuous x).disjoint (T25Space.t2_5 this)
    (tendsto_lift'_closure_nhds f.continuous y)

end PiBase
