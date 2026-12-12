module

public import Mathlib
public import PiBase.Properties.USSpace

/-!
# Cardinality bounds by the continuum
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- If `#Y ≤ 𝔠`, then there are at most `𝔠` sequences in `Y`. -/
lemma mk_nat_arrow_le_continuum {Y : Type*} (hY : #Y ≤ 𝔠) : #(ℕ → Y) ≤ 𝔠 := by
  calc #(ℕ → Y) = lift.{0} #Y ^ lift.{_} #ℕ := mk_arrow _ _
    _ ≤ 𝔠 ^ ℵ₀ := by
      rw [mk_nat, lift_aleph0]
      exact power_le_power_right (lift_le_continuum.2 hY)
    _ = 𝔠 := continuum_power_aleph0

/-- In a US space, the sequential closure of a set of cardinality at most `𝔠` has cardinality
at most `𝔠`. -/
lemma mk_seqClosure_le_continuum {X : Type*} [TopologicalSpace X] [USSpace X] {s : Set X}
    (hs : #s ≤ 𝔠) : #(seqClosure s) ≤ 𝔠 := by
  have key : ∀ a : seqClosure s, ∃ x : ℕ → s, Tendsto (fun n ↦ (x n : X)) atTop (𝓝 a) := by
    rintro ⟨a, x, hx, hxa⟩
    exact ⟨fun n ↦ ⟨x n, hx n⟩, hxa⟩
  choose g hg using key
  have hinj : Function.Injective g := by
    intro a b hab
    have := hg b
    rw [← hab] at this
    exact Subtype.ext (USSpace.eq_of_tendsto _ _ _ (hg a) this)
  exact (mk_le_of_injective hinj).trans (mk_nat_arrow_le_continuum hs)

end PiBase
