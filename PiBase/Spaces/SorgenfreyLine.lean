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
abbrev SorgenfreyLine := WithTopology ℝ <|
  generateFrom {S | ∃ a b : ℝ, S = {x : ℝ | a ≤ x ∧ x < b}}

end PiBase
