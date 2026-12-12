module

public import Mathlib
public import PiBase.Properties.EberleinCompactSpace

/-!
# T000219: Metrizable ∧ Compact ⇒ Eberlein compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Metrizable ∧ Compact ⇒ Eberlein compact -/
@[pibase topology T000219]
theorem eberleinCompactSpace_of_metrizableSpace_of_compactSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] :
    EberleinCompactSpace X := by
  let := TopologicalSpace.metrizableSpaceMetric X
  refine ⟨?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨PEmpty, fun x ↦ isEmptyElim x, ⟨⟨Subsingleton.elim _ _⟩, fun x ↦ isEmptyElim x⟩,
      fun x ↦ isEmptyElim x⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  let f : X → ULift.{u_1} ℕ → ℝ := fun x n ↦ min (dist x (d n.down)) 1 / (n.down + 1)
  have hfc : Continuous f := continuous_pi fun n ↦
    ((continuous_id.dist continuous_const).min continuous_const).div_const _
  have hfi : Function.Injective f := by
    intro x y hxy
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := hd.exists_dist_lt x (half_pos (lt_min hε one_pos))
    have h := congrFun hxy ⟨n⟩
    simp only [f] at h
    have hpos : (0 : ℝ) < n + 1 := by positivity
    rw [div_left_inj₀ hpos.ne'] at h
    have hx1 : dist x (d n) < 1 := by linarith [min_le_right ε 1]
    have hxn : min (dist x (d n)) 1 = dist x (d n) := min_eq_left hx1.le
    have hyn : dist y (d n) < min ε 1 / 2 := by
      by_contra! H
      have : min (dist y (d n)) 1 < min ε 1 / 2 := by rw [← h, hxn]; exact hn
      rcases min_choice (dist y (d n)) 1 with h' | h' <;> rw [h'] at this <;>
        linarith [min_le_right ε 1]
    calc dist x y ≤ dist x (d n) + dist y (d n) := dist_triangle_right _ _ _
      _ ≤ min ε 1 := by linarith
      _ ≤ ε := min_le_left _ _
  refine ⟨ULift.{u_1} ℕ, f, (hfc.isClosedEmbedding hfi).isEmbedding, fun x ε hε ↦ ?_⟩
  refine ((Set.finite_Iic ⌈1 / ε⌉₊).preimage ULift.down_injective.injOn).subset ?_
  intro n hn
  have hn : ε ≤ |f x n| := hn
  have hpos : (0 : ℝ) < n.down + 1 := by positivity
  have hle : |f x n| ≤ 1 / (n.down + 1) := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (min_le_right _ _) hpos.le
  have h1 : (n.down : ℝ) + 1 ≤ 1 / ε := (le_one_div hε hpos).1 (hn.trans hle)
  have h2 : (n.down : ℝ) ≤ ⌈1 / ε⌉₊ := by linarith [Nat.le_ceil (1 / ε)]
  exact Nat.cast_le.1 h2


end PiBase
