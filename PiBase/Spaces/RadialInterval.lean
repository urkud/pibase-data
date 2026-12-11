module

public import Mathlib

/-!
# Radial interval topology on $\mathbb R^2$ (S000135)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- The equivalence relation on the disjoint union of continuum-many copies of `ℝ`
identifying the `0` of every copy. -/
def radialIntervalSetoid : Setoid (Σ _ : ℝ, ℝ) where
  r p q := p = q ∨ (p.2 = 0 ∧ q.2 = 0)
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | ⟨hx, hy⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨hy, hx⟩
    · rintro x y z (h | ⟨hx, hy⟩) (h' | ⟨hy', hz⟩)
      · exact Or.inl (h.trans h')
      · subst h; exact Or.inr ⟨hy', hz⟩
      · subst h'; exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩

/-- **S000135** — Radial interval topology on `ℝ²`: homeomorphic to the quotient of the
disjoint union of continuum-many copies of `ℝ` (S000025) with the points `0` of all copies
identified to a single point. -/
@[pibase topology S000135]
abbrev RadialInterval := Quotient radialIntervalSetoid

end PiBase
