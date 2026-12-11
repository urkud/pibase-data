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
structure BoxProductReals where
  /-- a sequence of real numbers -/
  val : ℕ → ℝ

instance : TopologicalSpace BoxProductReals :=
  generateFrom
    {S | ∃ U : ℕ → Set ℝ, (∀ i, IsOpen (U i)) ∧ S = {f : BoxProductReals | ∀ i, f.val i ∈ U i}}

end PiBase
