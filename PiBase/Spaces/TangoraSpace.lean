module

public import Mathlib
public import PiBase.Spaces.Common.IsRatReal

/-!
# Tangora's connected space (S000130)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- A real number is a dyadic rational `m / 2^n`. -/
def IsDyadic (x : ℝ) : Prop := ∃ (m : ℤ) (n : ℕ), x = (m : ℝ) / (2 : ℝ) ^ n

/-- **S000130** — Tangora's connected space: `ℝ` with the topology extending the Euclidean
topology by declaring the dyadic rationals `A` and the non-dyadic rationals `B` open, along
with the sets `{c} ∪ ((c-δ, c+δ) ∖ C)` for `c` irrational and `δ > 0` (here `C` is the set of
irrationals). -/
@[pibase topology S000130]
abbrev TangoraSpace := WithTopology ℝ <|
  generateFrom
    ({S | ∃ V : Set ℝ, IsOpen V ∧ S = {x : ℝ | x ∈ V}} ∪
      {{x : ℝ | IsDyadic x}} ∪
      {{x : ℝ | IsRatReal x ∧ ¬ IsDyadic x}} ∪
      {S | ∃ (c δ : ℝ), Irrational c ∧ 0 < δ ∧
        S = {x : ℝ | x = c ∨ (c - δ < x ∧ x < c + δ ∧ ¬ Irrational x)}})

end PiBase
