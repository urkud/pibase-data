module

public import Mathlib
public import PiBase.Spaces.RightRayNat

/-!
# Integer broom (S000118)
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

end PiBase
