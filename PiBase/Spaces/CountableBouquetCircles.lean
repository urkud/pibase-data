module

public import Mathlib

/-!
# Countable bouquet of circles (S000139)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- The equivalence relation on `ℝ` identifying all integers to a single point. -/
def bouquetSetoid : Setoid ℝ where
  r x y := x = y ∨ ((∃ m : ℤ, (m : ℝ) = x) ∧ (∃ n : ℤ, (n : ℝ) = y))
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

/-- **S000139** — Countable bouquet of circles: the quotient `ℝ / ℤ` of `ℝ` (with its
Euclidean topology) obtained by identifying all the integers to a single point. -/
@[pibase topology S000139]
abbrev CountableBouquetCircles := Quotient bouquetSetoid

end PiBase
