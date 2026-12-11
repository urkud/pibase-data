module

public import Mathlib

/-!
# Either-Or Topology (S000014)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000014** — Either-Or topology on `[-1,1]`:
`U` is open iff `0 ∉ U` or `(-1,1) ⊆ U`. -/
@[pibase topology S000014]
structure EitherOr where
  /-- a real number in `[-1,1]` -/
  val : ℝ
  /-- proof that the value lies in `[-1,1]` -/
  mem : -1 ≤ val ∧ val ≤ 1

instance : TopologicalSpace EitherOr :=
  generateFrom
    ({S | ∃ x : ℝ, x ≠ 0 ∧ S = {p : EitherOr | p.val = x}} ∪
      {{p : EitherOr | -1 < p.val ∧ p.val < 1}})

end PiBase
