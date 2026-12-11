module

public import Mathlib

/-!
# Either-Or Topology (S000014)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- The underlying set of `EitherOr`. -/
abbrev EitherOr.Carrier := {x : ℝ // -1 ≤ x ∧ x ≤ 1}

/-- **S000014** — Either-Or topology on `[-1,1]`:
`U` is open iff `0 ∉ U` or `(-1,1) ⊆ U`. -/
@[pibase topology S000014]
abbrev EitherOr := WithTopology EitherOr.Carrier <|
  generateFrom
    ({S | ∃ x : ℝ, x ≠ 0 ∧ S = {p : EitherOr.Carrier | p.val = x}} ∪
      {{p : EitherOr.Carrier | -1 < p.val ∧ p.val < 1}})

end PiBase
