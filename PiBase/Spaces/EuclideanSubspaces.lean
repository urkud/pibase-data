module

public import Mathlib
public import PiBase.Constructors

/-!
# pi-base Euclidean subspaces

Spaces defined as subsets of `ℝ`, `ℝ²` or `ℝ³` with the subspace topology:
`S000112`–`S000117`, `S000158`, `S000169`, `S000170`, `S000176`, `S000201`,
`S000202`, `S000205`, `S000210`, `S000225`.
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000158** — Unit interval `[0,1]` with the subspace topology from `ℝ`. -/
@[pibase topology S000158]
abbrev UnitInterval := ↥unitInterval

/-- **S000210** — Half-open interval `[0,1)` with the subspace topology from `ℝ`. -/
@[pibase topology S000210]
abbrev IntervalIco01 := ↥(Set.Ico (0 : ℝ) 1)

/-- **S000176** — Euclidean plane `ℝ²` with the product topology. -/
@[pibase topology S000176]
abbrev EuclideanPlane := ℝ × ℝ

/-- **S000225** — Closed upper half-plane `{(x,y) : y ≥ 0}` with the subspace topology. -/
@[pibase topology S000225]
abbrev ClosedUpperHalfPlane := {p : ℝ × ℝ // 0 ≤ p.2}

/-- **S000170** — Circle `S¹`: the unit circle in `ℝ²` with the subspace topology. -/
@[pibase topology S000170]
abbrev Circle := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}

/-- **S000169** — Sphere `S²`: the unit sphere in `ℝ³` with the subspace topology. -/
@[pibase topology S000169]
abbrev Sphere2 := {p : ℝ × ℝ × ℝ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

/-- **S000113** — Topologist's sine curve:
`{(x, sin(1/x)) : x ∈ (0,1]} ∪ {(0,0)}` with the subspace topology from `ℝ²`. -/
@[pibase topology S000113]
abbrev TopologistsSineCurve :=
  {p : ℝ × ℝ // (0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = Real.sin (1 / p.1)) ∨ p = (0, 0)}

/-- **S000114** — Closed topologist's sine curve:
`{(x, sin(1/x)) : x ∈ (0,1]} ∪ {(0,y) : y ∈ [-1,1]}`. -/
@[pibase topology S000114]
abbrev ClosedTopologistsSineCurve :=
  {p : ℝ × ℝ // (0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = Real.sin (1 / p.1)) ∨
    (p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1)}

/-- **S000115** — Extended topologist's sine curve:
the closed topologist's sine curve together with the segment `{(x,1) : x ∈ [0,1]}`. -/
@[pibase topology S000115]
abbrev ExtendedTopologistsSineCurve :=
  {p : ℝ × ℝ // (0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = Real.sin (1 / p.1)) ∨
    (p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1) ∨ (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 1)}

/-- **S000116** — Infinite broom: the union of the segments `L_n` from `(0,0)` to
`(1, 1/(n+1))` together with `(1/2, 1] × {0}`, as a subspace of `ℝ²`. -/
@[pibase topology S000116]
abbrev InfiniteBroom :=
  {p : ℝ × ℝ // (∃ (n : ℕ) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ p = (t, t / (n + 1))) ∨
    (1 / 2 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0)}

/-- **S000117** — Closed infinite broom: the union of the segments `L_n` from `(0,0)` to
`(1, 1/(n+1))` together with the full segment `[0,1] × {0}`. -/
@[pibase topology S000117]
abbrev ClosedInfiniteBroom :=
  {p : ℝ × ℝ // (∃ (n : ℕ) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ p = (t, t / (n + 1))) ∨
    (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0)}

/-- **S000112** — Nested rectangles in the real plane: the lines `x = 1` and `x = -1`
together with the boundaries `R_n` of the rectangles centered at the origin with height
`2n` and width `2n/(n+1)`, as a subspace of `ℝ²`. -/
@[pibase topology S000112]
abbrev NestedRectangles :=
  {p : ℝ × ℝ // p.1 = 1 ∨ p.1 = -1 ∨
    ∃ n : ℕ, 1 ≤ n ∧
      ((|p.1| = (n : ℝ) / (n + 1) ∧ |p.2| ≤ n) ∨ (|p.2| = (n : ℝ) ∧ |p.1| ≤ (n : ℝ) / (n + 1)))}

/-- **S000201** — Infinite earring (Hawaiian earring): the union of the circles of radius
`1/n` centered at `(1/n, 0)` for `n ≥ 1`, as a subspace of `ℝ²`. -/
@[pibase topology S000201]
abbrev InfiniteEarring :=
  {p : ℝ × ℝ // ∃ n : ℕ, 1 ≤ n ∧ (p.1 - 1 / n) ^ 2 + p.2 ^ 2 = (1 / n) ^ 2}

/-- **S000202** — Metric fan with `ω`-many spines:
`{(0,0)} ∪ {(1/m, 1/(mn)) : m, n ∈ ℤ⁺}`, as a subspace of `ℝ²`. -/
@[pibase topology S000202]
abbrev MetricFan :=
  {p : ℝ × ℝ // p = (0, 0) ∨ ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ p = ((1 : ℝ) / m, 1 / ((m : ℝ) * n))}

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
