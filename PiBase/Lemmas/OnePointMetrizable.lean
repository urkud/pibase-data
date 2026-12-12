module

public import Mathlib

/-!
# Metrizability of a space with one non-isolated point

If all points of `Y` except `x₀` are isolated and `x₀` has a neighborhood basis of the sets
`{z | ρ z < ε}` for a function `ρ` vanishing only at `x₀`, then `Y` is metrizable, via the
ultrametric `d a b = max (ρ a) (ρ b)` for `a ≠ b`.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A space all of whose points but `x₀` are isolated, with a neighborhood basis
`{ρ < ε}` at `x₀`, is metrizable. -/
theorem metrizableSpace_of_isolated_of_basis {Y : Type*} [TopologicalSpace Y] (x₀ : Y)
    (ρ : Y → ℝ) (hρ0 : ∀ a, 0 ≤ ρ a) (hρ : ∀ a, ρ a = 0 ↔ a = x₀)
    (hiso : ∀ a, a ≠ x₀ → IsOpen {a}) (hopen : ∀ ε > 0, IsOpen {z | ρ z < ε})
    (hbasis : ∀ s, IsOpen s → x₀ ∈ s → ∃ ε > 0, {z | ρ z < ε} ⊆ s) : MetrizableSpace Y := by
  classical
  let d : Y → Y → ℝ := fun a b ↦ if a = b then 0 else max (ρ a) (ρ b)
  have hpos : ∀ a b, a ≠ b → 0 < d a b := by
    intro a b hab
    simp only [d, if_neg hab]
    by_cases ha : a = x₀
    · have : b ≠ x₀ := fun h ↦ hab (ha.trans h.symm)
      exact lt_max_of_lt_right (lt_of_le_of_ne (hρ0 b) (fun h ↦ this ((hρ b).1 h.symm)))
    · exact lt_max_of_lt_left (lt_of_le_of_ne (hρ0 a) (fun h ↦ ha ((hρ a).1 h.symm)))
  have hx₀ : ∀ z, z ≠ x₀ → d x₀ z = ρ z := by
    intro z hz
    simp only [d, if_neg (Ne.symm hz)]
    rw [(hρ x₀).2 rfl]
    exact max_eq_right (hρ0 z)
  letI : MetricSpace Y := MetricSpace.ofDistTopology d (fun x ↦ by simp [d])
    (fun x y ↦ by
      by_cases h : x = y
      · simp [d, h]
      · simp [d, h, Ne.symm h, max_comm])
    (fun x y z ↦ by
      by_cases hxz : x = z
      · simp only [d, hxz, if_true]
        have := hpos y z
        by_cases hyz : y = z
        · simp [d, hyz]
        · have := hpos y z hyz
          have h2 : 0 ≤ d z y := by simp only [d]; split_ifs <;> simp [hρ0]
          simp only [d] at *; split_ifs at * <;> linarith
      · by_cases hxy : x = y
        · subst hxy; simp [d, hxz]
        · by_cases hyz : y = z
          · subst hyz; simp [d, hxy]
          · simp only [d, if_neg hxz, if_neg hxy, if_neg hyz]
            have h1 := hρ0 y
            have h2 := hρ0 x
            have h3 := hρ0 z
            have h4 := le_max_left (ρ x) (ρ y)
            have h5 := le_max_right (ρ x) (ρ y)
            have h6 := le_max_left (ρ y) (ρ z)
            have h7 := le_max_right (ρ y) (ρ z)
            exact max_le (by linarith) (by linarith))
    (fun s ↦ by
      constructor
      · intro hs y hy
        by_cases hyx : y = x₀
        · subst hyx
          obtain ⟨ε, hε, hεs⟩ := hbasis s hs hy
          refine ⟨ε, hε, fun z hz ↦ ?_⟩
          by_cases hzx : z = y
          · exact hzx ▸ hy
          · rw [hx₀ z hzx] at hz
            exact hεs hz
        · refine ⟨ρ y, lt_of_le_of_ne (hρ0 y) (fun h ↦ hyx ((hρ y).1 h.symm)), fun z hz ↦ ?_⟩
          by_contra hzs
          have hzy : y ≠ z := fun h ↦ hzs (h ▸ hy)
          simp only [d, if_neg hzy] at hz
          exact absurd hz (not_lt.2 (le_max_left _ _))
      · intro h
        rw [isOpen_iff_forall_mem_open]
        intro y hy
        obtain ⟨ε, hε, hεs⟩ := h y hy
        by_cases hyx : y = x₀
        · subst hyx
          refine ⟨{z | ρ z < ε}, fun z hz ↦ ?_, hopen ε hε, ?_⟩
          · by_cases hzx : z = y
            · exact hzx ▸ hy
            · exact hεs z (by rw [hx₀ z hzx]; exact hz)
          · show ρ y < ε
            rw [(hρ y).2 rfl]; exact hε
        · refine ⟨{y}, fun z hz ↦ ?_, hiso y hyx, rfl⟩
          exact (show z = y from hz) ▸ hy)
    (fun x y hxy ↦ by
      by_contra hne
      exact absurd hxy (hpos x y hne).ne')
  exact inferInstance

end PiBase
