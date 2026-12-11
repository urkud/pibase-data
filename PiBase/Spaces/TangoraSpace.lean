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
structure TangoraSpace where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace TangoraSpace :=
  generateFrom
    ({S | ∃ V : Set ℝ, IsOpen V ∧ S = {x : TangoraSpace | x.val ∈ V}} ∪
      {{x : TangoraSpace | IsDyadic x.val}} ∪
      {{x : TangoraSpace | IsRatReal x.val ∧ ¬ IsDyadic x.val}} ∪
      {S | ∃ (c δ : ℝ), Irrational c ∧ 0 < δ ∧
        S = {x : TangoraSpace | x.val = c ∨ (c - δ < x.val ∧ x.val < c + δ ∧ ¬ Irrational x.val)}})

end PiBase
