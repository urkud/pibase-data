module

public import Mathlib

/-!
# Cofinite topology on $\omega$ extended by a non-open generic point (S000048)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000048** — The cofinite topology on `ω` extended by a non-open generic point `p`:
a nonempty set is open iff it contains `p` and has finite complement. The generic point `p`
is modeled by `none : Option ℕ`. This is homeomorphic to `Spec ℤ`. -/
@[pibase topology S000048]
structure GenericPointCofinite where
  /-- a point of `Option ℕ` (`none` is the generic point) -/
  val : Option ℕ

instance : TopologicalSpace GenericPointCofinite :=
  generateFrom
    {S | (∃ x ∈ S, x.val = none) ∧ Sᶜ.Finite}

end PiBase
