module

public import Mathlib

/-!
# Deleted integer topology on $\mathbb R\setminus\mathbb Z$ (S000006)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- The underlying set of `DeletedInteger`. -/
abbrev DeletedInteger.Carrier := {x : ℝ // ∀ n : ℤ, (n : ℝ) ≠ x}

/-- **S000006** — Deleted integer topology on `ℝ ∖ ℤ`:
the topology with basis the open unit intervals `(n, n+1)` for `n ∈ ℤ`. -/
@[pibase topology S000006]
abbrev DeletedInteger := WithTopology DeletedInteger.Carrier <|
  generateFrom {S | ∃ n : ℤ, S = {x : DeletedInteger.Carrier | (n : ℝ) < x.val ∧ x.val < n + 1}}

end PiBase
