module

public import Mathlib

/-!
# Arens-Fort Space (S000023)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000023** — Arens-Fort space on `ℕ × ℕ`: every point except `(0,0)` is isolated,
and a set containing `(0,0)` is open iff it contains all but finitely many points in
all but finitely many columns. -/
@[pibase topology S000023]
structure ArensFort where
  /-- the underlying pair of natural numbers -/
  val : ℕ × ℕ

instance : TopologicalSpace ArensFort :=
  generateFrom
    ({S | ∃ p : ℕ × ℕ, p ≠ (0, 0) ∧ S = {x : ArensFort | x.val = p}} ∪
      {S | ∃ (F : Finset ℕ) (g : ℕ → Finset ℕ),
        S = {x : ArensFort | x.val = (0, 0) ∨ (x.val.1 ∉ F ∧ x.val.2 ∉ g x.val.1)}})

end PiBase
