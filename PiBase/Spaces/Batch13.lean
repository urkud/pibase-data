module

public import Mathlib
public import PiBase.Constructors
public import PiBase.Spaces.Batch03

/-!
# pi-base spaces: Batch 13

The Arens square (S000072).
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- Membership in the "open part" `S = ((0,1)_ℚ ∖ {1/2}) × (0,1)_ℚ` of the Arens square. -/
def arensS (v : ℝ × ℝ) : Prop :=
  IsRatReal v.1 ∧ 0 < v.1 ∧ v.1 < 1 ∧ v.1 ≠ 1 / 2 ∧ IsRatReal v.2 ∧ 0 < v.2 ∧ v.2 < 1

/-- **S000072** — Arens square: `X = S ∪ {⟨0,0⟩, ⟨1,0⟩} ∪ {⟨1/2, r√2⟩ : r ∈ (0, 1/√2)_ℚ}`,
where the points of `S` have their Euclidean (subspace) neighborhoods and the three kinds of
special points have the local bases `U_n` described in the pi-base entry. -/
@[pibase topology S000072]
structure ArensSquare where
  /-- a point of `X ⊆ ℝ²` -/
  val : ℝ × ℝ
  /-- proof the point lies in the carrier set -/
  mem : arensS val ∨ val = (0, 0) ∨ val = (1, 0) ∨
    (val.1 = 1 / 2 ∧ ∃ r : ℚ, 0 < r ∧ (r : ℝ) < 1 / Real.sqrt 2 ∧ val.2 = r * Real.sqrt 2)

instance : TopologicalSpace ArensSquare :=
  generateFrom
    ({S | ∃ V : Set (ℝ × ℝ), IsOpen V ∧ S = {x : ArensSquare | arensS x.val ∧ x.val ∈ V}} ∪
      {S | ∃ n : ℕ, 1 ≤ n ∧ S = {x : ArensSquare | x.val = (0, 0) ∨
        (IsRatReal x.val.1 ∧ 0 < x.val.1 ∧ x.val.1 < 1 / 4 ∧
          IsRatReal x.val.2 ∧ 0 < x.val.2 ∧ x.val.2 < 1 / (n : ℝ))}} ∪
      {S | ∃ n : ℕ, 1 ≤ n ∧ S = {x : ArensSquare | x.val = (1, 0) ∨
        (IsRatReal x.val.1 ∧ 3 / 4 < x.val.1 ∧ x.val.1 < 1 ∧
          IsRatReal x.val.2 ∧ 0 < x.val.2 ∧ x.val.2 < 1 / (n : ℝ))}} ∪
      {S | ∃ (r : ℚ) (n : ℕ), 0 < r ∧ (r : ℝ) < 1 / Real.sqrt 2 ∧ 1 ≤ n ∧
        S = {x : ArensSquare | 1 / 4 < x.val.1 ∧ x.val.1 < 3 / 4 ∧
          r * Real.sqrt 2 - 1 / (n : ℝ) < x.val.2 ∧ x.val.2 < r * Real.sqrt 2 + 1 / (n : ℝ)}})

end PiBase
