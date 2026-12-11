module

public import Mathlib
public import PiBase.Spaces.ClosedLongRay
public import PiBase.Spaces.Common.longRayBot
public import PiBase.Spaces.LongRay

/-!
# Long circle (S000196)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- The minimum point `↑(0,0)` of the closed long ray (S000039). -/
def closedLongRayBot : ClosedLongRay := (longRayBot : WithTop LongRay)

/-- The maximum point `⊤` of the closed long ray (S000039). -/
def closedLongRayTop : ClosedLongRay := (⊤ : WithTop LongRay)

theorem closedLongRayBot_ne_top : closedLongRayBot ≠ closedLongRayTop := by
  unfold closedLongRayBot closedLongRayTop
  exact WithTop.coe_ne_top

/-- The equivalence relation on the closed long ray identifying its initial and final
points. -/
def longCircleSetoid : Setoid ClosedLongRay where
  r x y := x = y ∨ (x = closedLongRayBot ∧ y = closedLongRayTop) ∨
    (x = closedLongRayTop ∧ y = closedLongRayBot)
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
        · exact absurd (hy.symm.trans hy') closedLongRayBot_ne_top.symm
        · exact Or.inl (hx.trans hz.symm)
      · rcases hyz with h' | ⟨hy', hz⟩ | ⟨hy', hz⟩
        · rw [← h']; exact Or.inr (Or.inr ⟨hx, hy⟩)
        · exact Or.inl (hx.trans hz.symm)
        · exact absurd (hy.symm.trans hy') closedLongRayBot_ne_top

/-- **S000196** — Long circle: the quotient of the closed long ray (S000039) identifying its
initial and final points. -/
@[pibase topology S000196]
abbrev LongCircle := Quotient longCircleSetoid

end PiBase
