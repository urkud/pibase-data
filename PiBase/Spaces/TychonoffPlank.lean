module

public import Mathlib
public import PiBase.Spaces.OrdinalOmega1Plus1

/-!
# Tychonoff plank (S000078)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000078** — Tychonoff plank `[0, ω₁] × [0, ω]`, the product of S000036 and
S000020 (the convergent sequence `ω + 1 = OnePoint ℕ`). -/
@[pibase topology S000078]
abbrev TychonoffPlank := OrdinalOmega1Plus1 × OnePoint ℕ

end PiBase
