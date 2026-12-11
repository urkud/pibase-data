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
abbrev BoxProductOmegaPlus := WithTopology (∀ n : ℕ, {o : Ordinal.{0} // o ≤ ω_ (n + 1 : Ordinal)}) <|
  generateFrom
    {S | ∃ U : ∀ n : ℕ, Set {o : Ordinal.{0} // o ≤ ω_ (n + 1 : Ordinal)},
      (∀ n, IsOpen (U n)) ∧ S = {f : (∀ n : ℕ, {o : Ordinal.{0} // o ≤ ω_ (n + 1 : Ordinal)}) | ∀ n, f n ∈ U n}}

end PiBase
