module

public import Mathlib
public import PiBase.Lemmas.PointedExtension
public import PiBase.Properties.CutPointSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.SigmaRelativelyCompactSpace

/-!
# More generic traits of the pointed extensions of `ℝ`
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

namespace PtReal

variable {D : Set ℝ}

lemma not_semiregularSpace (hD : Dense D) (hDc : Dense Dᶜ) :
    ¬SemiregularSpace (PtReal D) := by
  rintro ⟨B, hB, hreg⟩
  obtain ⟨d, hd⟩ := hD.nonempty
  obtain ⟨O, hOB, hxO, hOD⟩ := hB.exists_subset_of_mem_open (a := (mk d : PtReal D))
    (show (mk d : PtReal D) ∈ r ⁻¹' D from hd) isOpen_preimage_r_D
  have hOo : IsOpen O := hB.isOpen hOB
  obtain ⟨V, hV, hxV, hVO⟩ := exists_isOpen_of_mem_isOpen hOo hxO
  have hsub : r ⁻¹' V ⊆ closure O := by
    intro y hy
    rw [mem_closure_iff]
    intro o ho hyo
    obtain ⟨V₂, hV₂, hyV₂, hV₂o⟩ := exists_isOpen_of_mem_isOpen ho hyo
    obtain ⟨e, he, heD⟩ := hD.inter_open_nonempty _ (hV.inter hV₂) ⟨r y, hy, hyV₂⟩
    exact ⟨mk e, hV₂o ⟨he.2, heD⟩, hVO ⟨he.1, heD⟩⟩
  have h1 : r ⁻¹' V ⊆ O := by
    rw [← hreg O hOB]
    exact interior_maximal hsub (isOpen_preimage_r hV)
  obtain ⟨z, hzV, hzc⟩ := hDc.inter_open_nonempty V hV ⟨_, hxV⟩
  exact hzc (hOD (h1 (show r (mk z : PtReal D) ∈ V from hzV)))

lemma cutPointSpace (hD : Dense D) : CutPointSpace (PtReal D) := by
  have := preconnectedSpace hD (D := D)
  refine ⟨⟨mk 0⟩, fun p hp ↦ ?_⟩
  obtain ⟨t, -, ht1, ht2⟩ := hp (r ⁻¹' Iio (r p)) (r ⁻¹' Ioi (r p)) (isOpen_preimage_r isOpen_Iio)
    (isOpen_preimage_r isOpen_Ioi)
    (fun x hx ↦ by
      rcases lt_trichotomy (r x) (r p) with h | h | h
      · exact .inl h
      · exact absurd (r_injective h) hx
      · exact .inr h)
    ⟨mk (r p - 1), fun h ↦ by simpa using congrArg r h,
      show r p - 1 < r p by linarith⟩
    ⟨mk (r p + 1), fun h ↦ by simpa using congrArg r h,
      show r p < r p + 1 by linarith⟩
  exact lt_asymm ht1 ht2

lemma continuous_add {c : ℝ} (hc : ∀ x ∈ D, x + c ∈ D) :
    Continuous (fun p : PtReal D ↦ (mk (r p + c) : PtReal D)) := by
  rw [continuous_def]
  intro s hs
  rw [isOpen_iff']
  intro p hp
  obtain ⟨V, hV, hpV, hVs⟩ := exists_isOpen_of_mem_isOpen hs hp
  refine ⟨(fun t ↦ t + c) ⁻¹' V, hV.preimage (continuous_id.add continuous_const), hpV, ?_⟩
  intro y hy
  exact hVs ⟨hy.1, hc _ hy.2⟩

/-- Translation by `c`, if `D + c = D`. -/
def translate (c : ℝ) (h1 : ∀ x ∈ D, x + c ∈ D) (h2 : ∀ x ∈ D, x + -c ∈ D) :
    PtReal D ≃ₜ PtReal D where
  toFun p := mk (r p + c)
  invFun p := mk (r p + -c)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_add h1
  continuous_invFun := continuous_add h2

lemma r_translate (c : ℝ) (h1 : ∀ x ∈ D, x + c ∈ D) (h2 : ∀ x ∈ D, x + -c ∈ D) (p : PtReal D) :
    r (translate c h1 h2 p) = r p + c := rfl

lemma not_fixedPointProperty (h1 : ∀ x ∈ D, x + 1 ∈ D) : ¬FixedPointProperty (PtReal D) := by
  rintro ⟨h⟩
  obtain ⟨x, hx⟩ := h ⟨_, continuous_add h1⟩
  have := congrArg r hx
  simp at this

lemma sigmaRelativelyCompactSpace (hDc : Dense Dᶜ) (hc : Dᶜ.Countable) :
    SigmaRelativelyCompactSpace (PtReal D) := by
  obtain ⟨f, hf⟩ := hc.exists_eq_range hDc.nonempty
  refine ⟨⟨fun n ↦ r ⁻¹' (D ∩ Icc (-(n : ℝ)) n) ∪ {p | ∃ j ≤ n, r p = f j}, ?_, ?_⟩⟩
  · refine eq_univ_of_forall fun p ↦ ?_
    by_cases hp : r p ∈ D
    · obtain ⟨n, hn⟩ := exists_nat_ge |r p|
      exact mem_iUnion.2 ⟨n, .inl ⟨hp, abs_le.1 hn⟩⟩
    · have : r p ∈ Dᶜ := hp
      rw [hf] at this
      obtain ⟨j, hj⟩ := this
      exact mem_iUnion.2 ⟨j, .inr ⟨j, le_rfl, hj.symm⟩⟩
  · intro n 𝒰 h𝒰
    have hcov : ∀ p : PtReal D, ∃ U ∈ 𝒰, p ∈ U := fun p ↦ by
      have : p ∈ ⋃₀ 𝒰 := h𝒰.2 ▸ mem_univ p
      simpa using this
    choose U hU hpU using hcov
    have hV : ∀ p : PtReal D, ∃ V, IsOpen V ∧ r p ∈ V ∧ r ⁻¹' (V ∩ D) ⊆ U p := fun p ↦
      exists_isOpen_of_mem_isOpen (h𝒰.1 _ (hU p)) (hpU p)
    choose V hVo hpV hVD using hV
    obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := -(n : ℝ)) (b := n)).elim_nhds_subcover
      (fun y ↦ V (mk y)) (fun y _ ↦ (hVo _).mem_nhds (hpV (mk y)))
    refine ⟨(fun y ↦ U (mk y)) '' (t : Set ℝ) ∪ (fun j ↦ U (mk (f j))) '' (Iic n),
      ?_, (t.finite_toSet.image _).union ((finite_Iic n).image _), ?_⟩
    · rintro _ (⟨y, -, rfl⟩ | ⟨j, -, rfl⟩) <;> exact hU _
    · rintro p (hp | ⟨j, hj, hpj⟩)
      · obtain ⟨hpD, hpI⟩ := hp
        obtain ⟨y, hyt, hpy⟩ := mem_iUnion₂.1 (ht hpI)
        exact ⟨_, .inl ⟨y, hyt, rfl⟩, hVD _ ⟨hpy, hpD⟩⟩
      · refine ⟨_, .inr ⟨j, hj, rfl⟩, ?_⟩
        have : p = mk (f j) := r_injective hpj
        rw [this]
        exact hpU _

end PtReal

end PiBase
