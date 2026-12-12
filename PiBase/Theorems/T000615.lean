module

public import Mathlib
public import PiBase.Properties.DevelopableSpace
public import PiBase.Properties.SemimetrizableSpace

/-!
# T000615: Developable ∧ $T_0$ ⇒ Semimetrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

private theorem bc_semimetric {X : Type*} [TopologicalSpace X] [T0Space X] (E : ℕ → X → X → Prop)
    (hsymm : ∀ n x y, E n x y → E n y x) (hanti : ∀ k m x y, k ≤ m → E m x y → E k x y)
    (hrefl : ∀ n x, E n x x)
    (hbasis : ∀ x, (𝓝 x).HasBasis (fun _ : ℕ => True) (fun n => {y | E n x y})) :
    ∃ d : X → X → ℝ, (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
      (∀ x y, d x y = d y x) ∧
      ∀ x, (𝓝 x).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {y | d x y < ε}) := by
  classical
  let d : X → X → ℝ := fun x y => if h : ∃ n, ¬E n x y then (1 / 2 : ℝ) ^ (Nat.find h) else 0
  have hlt : ∀ m x y, d x y < (1 / 2 : ℝ) ^ m ↔ E m x y := by
    intro m x y
    simp only [d]
    split_ifs with h
    · rw [pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)]
      constructor
      · intro hm
        have := Nat.find_min h hm
        simpa using this
      · intro hE
        by_contra hle
        push Not at hle
        exact Nat.find_spec h (hanti _ _ x y hle hE)
    · push Not at h
      exact ⟨fun _ => h m, fun _ => by positivity⟩
  have hd_symm : ∀ x y, d x y = d y x := by
    intro x y
    have : ∀ n, E n x y ↔ E n y x := fun n => ⟨hsymm _ _ _, hsymm _ _ _⟩
    simp only [d, this]
  have hd_nonneg : ∀ x y, 0 ≤ d x y := by
    intro x y
    simp only [d]
    split_ifs
    · positivity
    · exact le_rfl
  refine ⟨d, hd_nonneg, fun x y => ⟨fun h0 => ?_, fun h => ?_⟩, hd_symm, fun x => ?_⟩
  · have hE : ∀ n, E n x y := fun n => (hlt n x y).1 (by rw [h0]; positivity)
    have hE' : ∀ n, E n y x := fun n => hsymm _ _ _ (hE n)
    refine Inseparable.eq ?_
    rw [inseparable_iff_forall_isOpen]
    intro U hU
    constructor
    · intro hx
      obtain ⟨n, -, hn⟩ := (hbasis x).mem_iff.1 (hU.mem_nhds hx)
      exact hn (hE n)
    · intro hy
      obtain ⟨n, -, hn⟩ := (hbasis y).mem_iff.1 (hU.mem_nhds hy)
      exact hn (hE' n)
  · subst h
    have h' : ¬∃ n, ¬E n x x := fun ⟨n, hn⟩ => hn (hrefl n x)
    simp only [d, h', ↓reduceDIte]
  · refine (hbasis x).to_hasBasis (fun n _ => ⟨(1 / 2 : ℝ) ^ n, by positivity, ?_⟩) (fun ε hε => ?_)
    · intro y hy
      exact (hlt n x y).1 hy
    · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨m, trivial, fun y hy => ?_⟩
      exact lt_trans ((hlt m x y).2 hy) hm

/-- Developable ∧ $T_0$ ⇒ Semimetrizable -/
@[pibase topology T000615]
theorem semimetrizableSpace_of_developableSpace_of_t0Space (X : Type*) [TopologicalSpace X]
    [DevelopableSpace X] [T0Space X] :
    SemimetrizableSpace X := by
  obtain ⟨𝒰, h𝒰, hdev⟩ := DevelopableSpace.exists_development (X := X)
  have hstar : ∀ n x y, y ∈ pointStar x (𝒰 n) ↔ ∃ U ∈ 𝒰 n, x ∈ U ∧ y ∈ U := by
    intro n x y
    simp [pointStar, and_assoc]
  let E : ℕ → X → X → Prop := fun n x y => ∀ m ≤ n, ∃ U ∈ 𝒰 m, x ∈ U ∧ y ∈ U
  have hE : ∀ n x, {y | E n x y} = ⋂ m ∈ Iic n, pointStar x (𝒰 m) := by
    intro n x
    ext y
    simp only [E, mem_ofPred_eq, mem_iInter, mem_Iic, hstar]
  have hbasis : ∀ x, (𝓝 x).HasBasis (fun _ : ℕ => True) (fun n => {y | E n x y}) := by
    intro x
    rw [Filter.hasBasis_iff]
    intro t
    constructor
    · intro ht
      obtain ⟨n, -, hn⟩ := (hdev x).mem_iff.1 ht
      refine ⟨n, trivial, fun y hy => hn ?_⟩
      have := hy n le_rfl
      exact (hstar n x y).2 this
    · rintro ⟨n, -, hn⟩
      refine mem_of_superset ?_ hn
      rw [hE]
      exact (Filter.biInter_mem (finite_Iic n)).2 fun m _ => (hdev x).mem_of_mem trivial
  have hcov : ∀ n x, ∃ U ∈ 𝒰 n, x ∈ U := by
    intro n x
    have : x ∈ ⋃₀ 𝒰 n := by rw [(h𝒰 n).2]; trivial
    simpa using this
  obtain ⟨d, h1, h2, h3, h4⟩ := bc_semimetric E
    (fun n x y h m hm => by
      obtain ⟨U, hU, hxU, hyU⟩ := h m hm
      exact ⟨U, hU, hyU, hxU⟩)
    (fun k m x y hkm h j hj => h j (hj.trans hkm))
    (fun n x m _ => by
      obtain ⟨U, hU, hxU⟩ := hcov m x
      exact ⟨U, hU, hxU, hxU⟩) hbasis
  exact ⟨⟨d, h1, h2, h3, h4⟩⟩

end PiBase
