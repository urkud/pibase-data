module

public import Mathlib

/-!
# `BoxProductOmegaPlus`

An auxiliary construction shared by several spaces.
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

end PiBase
