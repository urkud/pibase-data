module

public import Mathlib

/-!
# Sorgenfrey line (S000043)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000043** — Sorgenfrey line: `ℝ` with basis the half-open intervals `[a, b)`. -/
@[pibase topology S000043]
structure SorgenfreyLine where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace SorgenfreyLine :=
  generateFrom {S | ∃ a b : ℝ, S = {x : SorgenfreyLine | a ≤ x.val ∧ x.val < b}}

end PiBase
