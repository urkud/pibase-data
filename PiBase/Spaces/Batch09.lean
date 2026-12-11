module

public import Mathlib
public import PiBase.Constructors

/-!
# pi-base spaces: Batch 09

Rudin's Dowker space and its Hewitt realcompactification (box products with cofinality
conditions), and the minimal Hausdorff topology.
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- The box product `∏ₙ (ω_{n+1} + 1)` (each factor an ordinal interval with its order
topology, the whole given the box topology). -/
structure BoxProductOmegaPlus where
  /-- a function `n ↦ f(n) ∈ [0, ω_{n+1}]` -/
  val : ∀ n : ℕ, {o : Ordinal.{0} // o ≤ ω_ (n + 1 : Ordinal)}

instance : TopologicalSpace BoxProductOmegaPlus :=
  generateFrom
    {S | ∃ U : ∀ n : ℕ, Set {o : Ordinal.{0} // o ≤ ω_ (n + 1 : Ordinal)},
      (∀ n, IsOpen (U n)) ∧ S = {f : BoxProductOmegaPlus | ∀ n, f.val n ∈ U n}}

/-- **S000138** — Rudin's Dowker space: the subspace of the box product `∏ₙ (ω_{n+1}+1)`
consisting of the functions `f` such that, for some `i`, `ω < cf(f(n)) < ω_i` for all `n`. -/
@[pibase topology S000138]
abbrev RudinDowker :=
  {f : BoxProductOmegaPlus // ∃ i : ℕ, ∀ n,
    Cardinal.aleph0 < (f.val n).val.cof ∧ (f.val n).val.cof < Cardinal.aleph i}

/-- **S000208** — Hewitt realcompactification of Rudin's Dowker space: the subspace of the
box product `∏ₙ (ω_{n+1}+1)` consisting of the functions `f` such that `ω < cf(f(n))` for
all `n`. -/
@[pibase topology S000208]
abbrev HewittRealcompactDowker :=
  {f : BoxProductOmegaPlus // ∀ n, Cardinal.aleph0 < (f.val n).val.cof}

/-- The linearly ordered set `A = {1, 2, 3, …, ω, …, -3, -2, -1}`, i.e. `ω + 1 + ω*`, with
its order topology. -/
abbrev MHOrder := Lex (WithTop ℕ ⊕ ℕᵒᵈ)

instance : TopologicalSpace MHOrder := Preorder.topology MHOrder

/-- **S000098** — Minimal Hausdorff topology: `X = A × ω ∪ {a, -a}` (modeled by
`(A × ω) ⊕ {a, -a}`), where `A = ω + 1 + ω*` and the ideal points `a`, `-a` have the
neighborhoods `M_n^+(a) = {a} ∪ {(i,j) : i < ω, j > n}` and
`M_n^-(-a) = {-a} ∪ {(i,j) : i > ω, j > n}`. -/
@[pibase topology S000098]
structure MinimalHausdorff where
  /-- a point of `(A × ω) ⊕ {a, -a}` -/
  val : (MHOrder × ℕ) ⊕ Bool

instance : TopologicalSpace MinimalHausdorff :=
  generateFrom
    ({S | ∃ V : Set (MHOrder × ℕ), IsOpen V ∧
        S = {x : MinimalHausdorff | ∃ p ∈ V, x.val = Sum.inl p}} ∪
      {S | ∃ n : ℕ, S = {x : MinimalHausdorff | x.val = Sum.inr false ∨
        ∃ (i : MHOrder) (j : ℕ), (∃ k : ℕ, i = toLex (Sum.inl (k : WithTop ℕ))) ∧ n < j ∧
          x.val = Sum.inl (i, j)}} ∪
      {S | ∃ n : ℕ, S = {x : MinimalHausdorff | x.val = Sum.inr true ∨
        ∃ (i : MHOrder) (j : ℕ), (∃ m : ℕ, i = toLex (Sum.inr (OrderDual.toDual m))) ∧ n < j ∧
          x.val = Sum.inl (i, j)}})

end PiBase
