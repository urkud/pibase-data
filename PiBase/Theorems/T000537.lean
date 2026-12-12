module

public import Mathlib
public import PiBase.Properties.HomogeneousSpace
public import PiBase.Properties.LocallyEuclideanHalfSpace
public import PiBase.Properties.LocallyNEuclideanSpace

/-!
# T000537: Locally a Euclidean half-space ∧ Homogeneous ⇒ Locally $n$-Euclidean
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally a Euclidean half-space ∧ Homogeneous ⇒ Locally $n$-Euclidean -/
@[pibase topology T000537]
theorem locallyNEuclideanSpace_of_locallyEuclideanHalfSpace_of_homogeneousSpace (X : Type*)
    [TopologicalSpace X] [LocallyEuclideanHalfSpace X] [HomogeneousSpace X] :
    LocallyNEuclideanSpace X := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact ⟨⟨0, fun x ↦ isEmptyElim x⟩⟩
  | inr _ =>
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨n, U, V, hU, hV, ⟨e⟩⟩ := LocallyEuclideanHalfSpace.exists_nhds x₀
  -- the embedding `F : U → ℝⁿ`
  let F : U → (Fin n → ℝ) := fun u ↦ ((e u : halfSpace n) : Fin n → ℝ)
  have hF : IsEmbedding F :=
    IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp e.isEmbedding)
  let S₀ : Set U := (↑) ⁻¹' interior U
  have hS₀ : IsOpen S₀ := isOpen_interior.preimage continuous_subtypeVal
  have hO : IsOpen (((↑) : V → halfSpace n) '' (e '' S₀)) :=
    hV.isOpenMap_subtypeVal _ (e.isOpenMap _ hS₀)
  obtain ⟨O', hO'o, hO'eq⟩ := isOpen_induced_iff.1 hO
  let x₀' : U := ⟨x₀, mem_of_mem_nhds hU⟩
  have hx₀' : x₀' ∈ S₀ := mem_interior_iff_mem_nhds.2 hU
  have hp : F x₀' ∈ O' := by
    have : (e x₀' : halfSpace n) ∈ ((↑) : V → halfSpace n) '' (e '' S₀) :=
      ⟨e x₀', mem_image_of_mem _ hx₀', rfl⟩
    rw [← hO'eq] at this
    exact this
  -- perturb `F x₀'` into the interior of the half-space
  let ev : Fin n → ℝ := fun i ↦ if i.val + 1 = n then 1 else 0
  let c : ℝ → (Fin n → ℝ) := fun t ↦ F x₀' + t • ev
  have hc : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
  have hc0 : (c ⁻¹' O') ∈ 𝓝 (0 : ℝ) :=
    (hO'o.preimage hc).mem_nhds (by simpa [c] using hp)
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hc0
  let Pos : Set (Fin n → ℝ) := ⋂ i : Fin n, {q | i.val + 1 = n → 0 < q i}
  have hPos : IsOpen Pos := isOpen_iInter_of_finite fun i ↦ by
    by_cases h : i.val + 1 = n
    · simpa [h] using isOpen_lt continuous_const (continuous_apply i)
    · simp [h]
  let W := O' ∩ Pos
  have hW : IsOpen W := hO'o.inter hPos
  have hq : c (ε / 2) ∈ W := by
    refine ⟨hεO (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith),
      mem_iInter.2 fun i hi ↦ ?_⟩
    have h0 : 0 ≤ F x₀' i := (e x₀' : halfSpace n).2 i hi
    simp only [c, ev, Pi.add_apply, Pi.smul_apply, hi, ite_true, smul_eq_mul, mul_one]
    linarith
  -- the set `S₁ ⊆ U` mapped onto `W`
  let S₁ : Set U := S₀ ∩ F ⁻¹' W
  have hS₁ : IsOpen S₁ := hS₀.inter (hW.preimage hF.continuous)
  have hrange : range (fun s : S₁ ↦ F s) = W := by
    ext w
    constructor
    · rintro ⟨s, rfl⟩; exact s.2.2
    · intro hw
      have : (⟨w, fun i hi ↦ (mem_iInter.1 hw.2 i hi).le⟩ : halfSpace n) ∈
          ((↑) : V → halfSpace n) '' (e '' S₀) := by rw [← hO'eq]; exact hw.1
      obtain ⟨v, ⟨u, hu, rfl⟩, hv⟩ := this
      refine ⟨⟨u, hu, ?_⟩, ?_⟩
      · show F u ∈ W
        simp only [F, hv]; exact hw
      · simp only [F, hv]
  have hemb : IsEmbedding (fun s : S₁ ↦ F s) := hF.comp IsEmbedding.subtypeVal
  let T : Set X := range (fun s : S₁ ↦ ((s : U) : X))
  have hembT : IsEmbedding (fun s : S₁ ↦ ((s : U) : X)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hTW : Nonempty (T ≃ₜ W) :=
    ⟨hembT.toHomeomorph.symm.trans (hemb.toHomeomorph.trans (Homeomorph.setCongr hrange))⟩
  have hT : IsOpen T := by
    obtain ⟨G, hG, hGeq⟩ := isOpen_induced_iff.1 hS₁
    have : T = G ∩ interior U := by
      ext x
      constructor
      · rintro ⟨⟨u, hu⟩, rfl⟩
        have hu1 : u ∈ S₀ := hu.1
        rw [← hGeq] at hu
        exact ⟨hu, hu1⟩
      · rintro ⟨hxG, hxU⟩
        have : (⟨x, interior_subset hxU⟩ : U) ∈ S₁ := by rw [← hGeq]; exact hxG
        exact ⟨⟨_, this⟩, rfl⟩
    rw [this]
    exact hG.inter isOpen_interior
  obtain ⟨w₀, hw₀⟩ : T.Nonempty := by
    obtain ⟨s, hs⟩ : c (ε / 2) ∈ range (fun s : S₁ ↦ F s) := hrange ▸ hq
    exact ⟨_, s, rfl⟩
  refine ⟨⟨n, fun z ↦ ?_⟩⟩
  obtain ⟨φ, hφ⟩ := HomogeneousSpace.exists_homeomorph w₀ z
  obtain ⟨h⟩ := hTW
  exact ⟨φ '' T, W, (φ.isOpenMap T hT).mem_nhds ⟨w₀, hw₀, hφ⟩, hW,
    ⟨(φ.image T).symm.trans h⟩⟩

end PiBase
