module

public import Mathlib

/-!
# Deleted integer topology on $\mathbb R\setminus\mathbb Z$ (S000006)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000006** — Deleted integer topology on `ℝ ∖ ℤ`:
the topology with basis the open unit intervals `(n, n+1)` for `n ∈ ℤ`. -/
@[pibase topology S000006]
structure DeletedInteger where
  /-- a real number that is not an integer -/
  val : ℝ
  /-- proof that the value is not an integer -/
  not_int : ∀ n : ℤ, (n : ℝ) ≠ val

instance : TopologicalSpace DeletedInteger :=
  generateFrom {S | ∃ n : ℤ, S = {x : DeletedInteger | (n : ℝ) < x.val ∧ x.val < n + 1}}

end PiBase
