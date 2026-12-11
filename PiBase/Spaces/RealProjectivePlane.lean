module

public import Mathlib
public import PiBase.Spaces.Sphere2

/-!
# Real projective plane $\mathbb RP^2$ (S000168)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal
open scoped Classical

/-- The antipodal equivalence relation on the sphere `S²` (S000169). -/
def antipodalSetoid : Setoid Sphere2 where
  r x y := x.val = y.val ∨ x.val = -y.val
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    · rintro x y z (hxy | hxy) (hyz | hyz)
      · exact Or.inl (hxy.trans hyz)
      · exact Or.inr (hxy.trans hyz)
      · exact Or.inr (by rw [hxy, hyz])
      · exact Or.inl (by rw [hxy, hyz, neg_neg])

/-- **S000168** — Real projective plane `ℝP²`: the quotient of the sphere `S²` (S000169)
identifying antipodal points. -/
@[pibase topology S000168]
abbrev RealProjectivePlane := Quotient antipodalSetoid

end PiBase
