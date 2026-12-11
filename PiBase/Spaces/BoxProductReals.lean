module

public import Mathlib

/-!
# Countable box product of reals (S000107)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000107** — Countable box product of reals: `ℝ^ω` with the box topology. -/
@[pibase topology S000107]
abbrev BoxProductReals := WithTopology (ℕ → ℝ) <|
  generateFrom
    {S | ∃ U : ℕ → Set ℝ, (∀ i, IsOpen (U i)) ∧ S = {f : (ℕ → ℝ) | ∀ i, f i ∈ U i}}

end PiBase
