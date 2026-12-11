module

public import Mathlib

/-!
# Warsaw circle (S000205)
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000205** — Warsaw circle:
`{(x, sin(1/x)) : x ∈ (0,1]} ∪ {(0,y) : y ∈ [-2,1]} ∪ {(x,-2) : x ∈ [0,1]} ∪
{(1,y) : y ∈ [-2, sin 1]}`, as a subspace of `ℝ²`. -/
@[pibase topology S000205]
abbrev WarsawCircle :=
  {p : ℝ × ℝ // (0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = Real.sin (1 / p.1)) ∨
    (p.1 = 0 ∧ -2 ≤ p.2 ∧ p.2 ≤ 1) ∨
    (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = -2) ∨
    (p.1 = 1 ∧ -2 ≤ p.2 ∧ p.2 ≤ Real.sin 1)}

end PiBase
