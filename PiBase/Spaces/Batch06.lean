module

public import Mathlib
public import PiBase.Constructors
public import PiBase.Spaces.Batch04

/-!
# pi-base spaces: Batch 06

Simplified Arens square, the Alexandroff square, Bing's Example G and Michael's subspace,
a converging sequence of non-Hausdorff spaces, and the Ellentuck topology.
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace
open scoped Classical

/-- **S000073** — Simplified Arens square: `S = (0,1)²` together with `(0,0)` and `(1,0)`,
where `S` has its Euclidean subspace topology and the two extra points have the local bases
`U_n(0,0) = {(0,0)} ∪ {(x,y) : x < 1/2, y < 1/n}` and
`U_n(1,0) = {(1,0)} ∪ {(x,y) : 1/2 < x, y < 1/n}`. -/
@[pibase topology S000073]
structure SimplifiedArensSquare where
  /-- a point of `S ∪ {(0,0), (1,0)}` -/
  val : ℝ × ℝ
  /-- proof the point lies in the carrier set -/
  mem : (0 < val.1 ∧ val.1 < 1 ∧ 0 < val.2 ∧ val.2 < 1) ∨ val = (0, 0) ∨ val = (1, 0)

instance : TopologicalSpace SimplifiedArensSquare :=
  generateFrom
    ({S | ∃ V : Set (ℝ × ℝ), IsOpen V ∧
        S = {p : SimplifiedArensSquare |
          (0 < p.val.1 ∧ p.val.1 < 1 ∧ 0 < p.val.2 ∧ p.val.2 < 1) ∧ p.val ∈ V}} ∪
      {S | ∃ n : ℕ, 1 ≤ n ∧ S = {p : SimplifiedArensSquare | p.val = (0, 0) ∨
        (0 < p.val.1 ∧ p.val.1 < 1 / 2 ∧ 0 < p.val.2 ∧ p.val.2 < 1 / (n : ℝ))}} ∪
      {S | ∃ n : ℕ, 1 ≤ n ∧ S = {p : SimplifiedArensSquare | p.val = (1, 0) ∨
        (1 / 2 < p.val.1 ∧ p.val.1 < 1 ∧ 0 < p.val.2 ∧ p.val.2 < 1 / (n : ℝ))}})

/-- **S000099** — Alexandroff square: the unit square `[0,1]²` where an off-diagonal point
`(x,y)` (`x ≠ y`) has the vertical-segment neighborhoods `{x} × (y-ε, y+ε)`, and a diagonal
point `(x,x)` has neighborhoods `S × (x-ε, x+ε)` with `S` a cofinite subset of `[0,1]`
containing `x`. -/
@[pibase topology S000099]
structure AlexandroffSquare where
  /-- a point of `[0,1]²` -/
  val : ℝ × ℝ
  /-- proof the point lies in `[0,1]²` -/
  mem : (0 ≤ val.1 ∧ val.1 ≤ 1) ∧ (0 ≤ val.2 ∧ val.2 ≤ 1)

instance : TopologicalSpace AlexandroffSquare :=
  generateFrom
    ({S | ∃ (a b ε : ℝ), a ≠ b ∧ 0 < ε ∧
        S = {p : AlexandroffSquare | p.val.1 = a ∧ b - ε < p.val.2 ∧ p.val.2 < b + ε}} ∪
      {S | ∃ (x ε : ℝ) (C : Set ℝ), 0 < ε ∧ x ∈ C ∧ Cᶜ.Finite ∧
        S = {p : AlexandroffSquare | p.val.1 ∈ C ∧ x - ε < p.val.2 ∧ p.val.2 < x + ε}})

/-- The point `x_r ∈ 2^(2^ℝ)` associated to `r ∈ ℝ`: `x_r(λ) = 1 ⟺ r ∈ λ`. -/
noncomputable def bingPoint (r : ℝ) : Set ℝ → Bool := fun lam => if r ∈ lam then true else false

/-- **S000136** — Bing's Example G: `X = 2^(2^ℝ)` (modeled by `Set ℝ → Bool`) where the
points of `M = {x_r : r ∈ ℝ}` have their usual product neighborhoods and all points of
`X ∖ M` are isolated. -/
@[pibase topology S000136]
structure BingExampleG where
  /-- a point of `2^(2^ℝ) = (Set ℝ → Bool)` -/
  val : Set ℝ → Bool

instance : TopologicalSpace BingExampleG :=
  generateFrom
    ({S | ∃ V : Set (Set ℝ → Bool), IsOpen V ∧ S = {x : BingExampleG | x.val ∈ V}} ∪
      {S | ∃ f : Set ℝ → Bool, (¬ ∃ r : ℝ, f = bingPoint r) ∧ S = {x : BingExampleG | x.val = f}})

/-- **S000137** — Michael's subspace of Bing's Example G: the subspace `Y = M ∪ F` of
S000136, where `F = {x : x(λ) = 1 for only finitely many λ}`. -/
@[pibase topology S000137]
abbrev MichaelBingSubspace :=
  {x : BingExampleG // (∃ r : ℝ, x.val = bingPoint r) ∨ {lam | x.val lam = true}.Finite}

/-- **S000186** — Converging sequence of non-Hausdorff spaces: for `Y` the one-point
compactification of the sequential fan (S000097), the space `X = (Y × ω) ∪ {∞}` (modeled by
`Option (Y × ℕ)`, `none = ∞`), where `Y × ω` is open with the product topology and the basic
neighborhoods of `∞` are `(Y × {m ≥ n}) ∪ {∞}`. -/
@[pibase topology S000186]
structure ConvergingNonHausdorff where
  /-- a point of `(Y × ω) ⊕ {∞}`, with `Y =` S000097 -/
  val : Option (OnePointSequentialFan × ℕ)

instance : TopologicalSpace ConvergingNonHausdorff :=
  generateFrom
    ({S | ∃ V : Set (OnePointSequentialFan × ℕ), IsOpen V ∧
        S = {x : ConvergingNonHausdorff | ∃ p ∈ V, x.val = some p}} ∪
      {S | ∃ n : ℕ, S = {x : ConvergingNonHausdorff | x.val = none ∨
        ∃ (y : OnePointSequentialFan) (m : ℕ), n ≤ m ∧ x.val = some (y, m)}})

/-- **S000223** — Ellentuck topology on `[ω]^ω` (the infinite subsets of `ω`): the topology
with basis the sets `[s, A] = {B : s ⊆ B ⊆ s ∪ A and max(s) < min(B ∖ s)}` for `s ⊆ ω`
finite and `A ⊆ ω` infinite. -/
@[pibase topology S000223]
structure Ellentuck where
  /-- an infinite subset of `ω` -/
  val : Set ℕ
  /-- proof the set is infinite -/
  inf : val.Infinite

instance : TopologicalSpace Ellentuck :=
  generateFrom
    {S | ∃ (s : Finset ℕ) (A : Set ℕ),
      S = {B : Ellentuck | (↑s ⊆ B.val) ∧ (B.val ⊆ ↑s ∪ A) ∧
        (∀ b ∈ B.val, b ∉ s → ∀ m ∈ s, m < b)}}

end PiBase
