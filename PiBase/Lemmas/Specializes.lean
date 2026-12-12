module

public import Mathlib

/-!
# Homotopies from specialization
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- If `f x ⤳ g x` for all `x`, then `f` and `g` are homotopic: the homotopy is `f` on
`[0, 1)` and `g` at time `1`. -/
theorem ContinuousMap.homotopic_of_specializes {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (h : ∀ x, f x ⤳ g x) : f.Homotopic g := by
  classical
  let H : unitInterval × X → Y := {q | q.1 = 1}.piecewise (fun q ↦ g q.2) (fun q ↦ f q.2)
  have hH : Continuous H :=
    (isClosed_eq continuous_fst continuous_const).continuous_piecewise_of_specializes
      (g.continuous.comp continuous_snd) (f.continuous.comp continuous_snd) fun q ↦ h q.2
  exact ⟨{ toFun := H
           continuous_toFun := hH
           map_zero_left := fun x ↦ by simp [H]
           map_one_left := fun x ↦ by simp [H] }⟩

end PiBase
