module

public import Mathlib
public import PiBase.Spaces.BingExampleG
public import PiBase.Spaces.Common.bingPoint

/-!
# Michael's subspace of Bing's Example G (S000137)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace
open scoped Classical

/-- **S000137** — Michael's subspace of Bing's Example G: the subspace `Y = M ∪ F` of
S000136, where `F = {x : x(λ) = 1 for only finitely many λ}`. -/
@[pibase topology S000137]
abbrev MichaelBingSubspace :=
  {x : BingExampleG // (∃ r : ℝ, x.ofTopology = bingPoint r) ∨ {lam | x.ofTopology lam = true}.Finite}

end PiBase
