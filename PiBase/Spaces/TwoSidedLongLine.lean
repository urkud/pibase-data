module

public import Mathlib
public import PiBase.Spaces.Common.longRayBot
public import PiBase.Spaces.LongRay

/-!
# Two-sided long line (S000149)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- The underlying ordered set of the two-sided long line: a reversed copy of the long ray
followed by the long ray, with its order topology. -/
abbrev TwoSidedLongOrder := Lex (LongRayᵒᵈ ⊕ LongRay)

instance : TopologicalSpace TwoSidedLongOrder := Preorder.topology TwoSidedLongOrder

/-- The center point coming from the reversed long ray (the image of the long ray's origin). -/
def twoSidedCenterLeft : TwoSidedLongOrder := toLex (Sum.inl (OrderDual.toDual longRayBot))

/-- The center point coming from the long ray (its origin). -/
def twoSidedCenterRight : TwoSidedLongOrder := toLex (Sum.inr longRayBot)

theorem twoSidedCenterLeft_ne_right : twoSidedCenterLeft ≠ twoSidedCenterRight := by
  intro h
  have := congrArg ofLex h
  simp only [twoSidedCenterLeft, twoSidedCenterRight, ofLex_toLex] at this
  cases this

/-- The equivalence relation on the two-sided long order identifying its two center points
(`max(L*)` and `min(L)`). -/
def twoSidedLongLineSetoid : Setoid TwoSidedLongOrder where
  r x y := x = y ∨ (x = twoSidedCenterLeft ∧ y = twoSidedCenterRight) ∨
    (x = twoSidedCenterRight ∧ y = twoSidedCenterLeft)
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨hy, hx⟩)
      · exact Or.inr (Or.inl ⟨hy, hx⟩)
    · rintro x y z hxy hyz
      rcases hxy with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [h]; exact hyz
      · rcases hyz with h' | ⟨hy', hz⟩ | ⟨hy', hz⟩
        · rw [← h']; exact Or.inr (Or.inl ⟨hx, hy⟩)
        · exact absurd (hy.symm.trans hy') twoSidedCenterLeft_ne_right.symm
        · exact Or.inl (hx.trans hz.symm)
      · rcases hyz with h' | ⟨hy', hz⟩ | ⟨hy', hz⟩
        · rw [← h']; exact Or.inr (Or.inr ⟨hx, hy⟩)
        · exact Or.inl (hx.trans hz.symm)
        · exact absurd (hy.symm.trans hy') twoSidedCenterLeft_ne_right

/-- **S000149** — Two-sided long line: the long ray (S000038) together with a mirror copy
extending in the opposite direction, obtained as the quotient of `L* ++ L` (a reversed long
ray followed by a long ray) identifying `max(L*)` with `min(L)`. -/
@[pibase topology S000149]
abbrev TwoSidedLongLine := Quotient twoSidedLongLineSetoid

end PiBase
