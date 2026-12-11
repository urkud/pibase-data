module

public import Mathlib

/-!
# $\mathbb{R}$ extended by a point with co-countable open neighborhoods (S000140)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000140** — `ℝ` extended by a point `∞` with co-countable open neighborhoods
(modeled by `Option ℝ`, `none = ∞`): `ℝ` is open with its Euclidean topology, and
neighborhoods of `∞` are `U ∪ {∞}` with `U` co-countable and Euclidean open. -/
@[pibase topology S000140]
abbrev RealCocountablePoint := WithTopology (Option ℝ) <|
  generateFrom
    ({S | ∃ V : Set ℝ, IsOpen V ∧ S = {x : (Option ℝ) | ∃ r ∈ V, x = some r}} ∪
      {S | ∃ V : Set ℝ, IsOpen V ∧ Vᶜ.Countable ∧
        S = {x : (Option ℝ) | x = none ∨ ∃ r ∈ V, x = some r}})

end PiBase
