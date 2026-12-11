module

public import Mathlib
public import PiBase.Constructors
public import PiBase.Spaces.Ordinals
public import PiBase.Spaces.FiniteAlexandrov
public import PiBase.Spaces.Batch07

/-!
# pi-base quotient spaces

Spaces defined as topological quotients: `S000118`, `S000139`, `S000196`.
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- The equivalence relation on `S000200 × S000020` identifying all points whose first
coordinate is `0`. -/
def integerBroomSetoid : Setoid (RightRayNat × OnePoint ℕ) where
  r x y := x = y ∨
    (Topology.WithUpperSet.toUpperSet.symm x.1 = 0 ∧ Topology.WithUpperSet.toUpperSet.symm y.1 = 0)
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

/-- **S000118** — Integer broom: the quotient of the product of S000200 (right ray topology
on `ω`) and S000020 (the convergent sequence `ω + 1`) identifying all points whose first
component is `0`. -/
@[pibase topology S000118]
abbrev IntegerBroom := Quotient integerBroomSetoid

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
