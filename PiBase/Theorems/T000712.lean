module

public import Mathlib
public import PiBase.Properties.DevelopableSpace

/-!
# T000712: Pseudometrizable ⇒ Developable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Pseudometrizable ⇒ Developable -/
@[pibase topology T000712]
theorem developableSpace_of_pseudoMetrizableSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] :
    DevelopableSpace X := by
  let := pseudoMetrizableSpacePseudoMetric X
  refine ⟨fun n : ℕ => {U | ∃ y, U = Metric.ball y (1 / ((n : ℝ) + 1))},
    fun n => ⟨?_, ?_⟩, fun x => ?_⟩
  · rintro _ ⟨y, rfl⟩; exact Metric.isOpen_ball
  · refine eq_univ_of_forall fun x => ⟨Metric.ball x (1 / ((n : ℝ) + 1)), ⟨x, rfl⟩, ?_⟩
    exact Metric.mem_ball_self Nat.one_div_pos_of_nat
  · refine (Metric.nhds_basis_ball_inv_nat_succ (x := x)).to_hasBasis
      (fun n _ => ⟨2 * n + 1, trivial, ?_⟩) fun n _ => ⟨n, trivial, ?_⟩
    · rintro z ⟨_, ⟨⟨y, rfl⟩, hxy⟩, hz⟩
      rw [Metric.mem_ball] at hxy hz ⊢
      have : (1 : ℝ) / ((↑(2 * n + 1) : ℝ) + 1) = 1 / ((n : ℝ) + 1) / 2 := by
        push_cast; field_simp; ring
      rw [this] at hxy hz
      calc dist z x ≤ dist z y + dist x y := by rw [dist_comm x y]; exact dist_triangle _ _ _
        _ < 1 / ((n : ℝ) + 1) := by linarith
    · intro z hz
      exact ⟨Metric.ball x (1 / ((n : ℝ) + 1)), ⟨⟨x, rfl⟩,
        Metric.mem_ball_self Nat.one_div_pos_of_nat⟩, hz⟩

end PiBase
