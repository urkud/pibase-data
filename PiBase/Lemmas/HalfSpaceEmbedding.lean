module

public import Mathlib
public import PiBase.Properties.Common

/-!
# Euclidean space embeds as an open subset of the half-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- There is an open embedding of `ℝⁿ` into the half-space `ℝⁿ₊` (apply `exp` to the last
coordinate). -/
theorem exists_isOpenEmbedding_halfSpace (n : ℕ) :
    ∃ ψ : (Fin n → ℝ) → halfSpace n, Topology.IsOpenEmbedding ψ := by
  classical
  let ι : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => if i.val + 1 = n then Real.exp (x i) else x i
  let ρ : (Fin n → ℝ) → (Fin n → ℝ) := fun y i => if i.val + 1 = n then Real.log (y i) else y i
  let A : Set (Fin n → ℝ) := {y | ∀ i : Fin n, i.val + 1 = n → 0 < y i}
  have hι : Continuous ι := continuous_pi fun i => by
    by_cases h : i.val + 1 = n
    · simp only [ι, h, if_true]; fun_prop
    · simp only [ι, h, if_false]; fun_prop
  have hA : IsOpen A := by
    have : A = ⋂ i : Fin n, {y | i.val + 1 = n → 0 < y i} := by ext; simp [A]
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases h : i.val + 1 = n
    · simp only [h, true_imp_iff]
      exact isOpen_lt continuous_const (continuous_apply i)
    · simp [h]
  have hρ : ContinuousOn ρ A := continuousOn_pi.2 fun i => by
    by_cases h : i.val + 1 = n
    · simp only [ρ, h, if_true]
      exact ContinuousOn.log (continuous_apply i).continuousOn fun y hy => (hy i h).ne'
    · simp only [ρ, h, if_false]; exact (continuous_apply i).continuousOn
  have hρι : ∀ x, ρ (ι x) = x := fun x => by
    ext i; by_cases h : i.val + 1 = n <;> simp [ρ, ι, h]
  have hιA : ∀ x, ι x ∈ A := fun x i h => by simp [ι, h, Real.exp_pos]
  let ψ : (Fin n → ℝ) → halfSpace n := fun x =>
    ⟨ι x, fun i h => by simp only [ι, h, if_true]; exact (Real.exp_pos _).le⟩
  have hψ : Continuous ψ := hι.subtype_mk _
  have hinj : Function.Injective ψ := fun a b hab => by
    have := congrArg (fun z : halfSpace n => ρ z.1) hab
    simpa [ψ, hρι] using this
  refine ⟨ψ, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hψ hinj ?_⟩
  intro W hW
  have himg : ψ '' W = Subtype.val ⁻¹' (A ∩ ρ ⁻¹' W) := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨x, hx, hxy⟩
      have : ι x = y := congrArg Subtype.val hxy
      subst this
      exact ⟨hιA x, by simpa [hρι] using hx⟩
    · rintro ⟨hyA, hyW⟩
      refine ⟨ρ y, hyW, Subtype.ext ?_⟩
      show ι (ρ y) = y
      ext i
      by_cases h : i.val + 1 = n
      · simp [ι, ρ, h, Real.exp_log (hyA i h)]
      · simp [ι, ρ, h]
  rw [himg]
  exact (hρ.isOpen_inter_preimage hA hW).preimage continuous_subtype_val

end PiBase
