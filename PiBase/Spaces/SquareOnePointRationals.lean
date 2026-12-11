module

public import Mathlib

/-!
# Square of one-point compactification of $\mathbb Q$ (S000031)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000031** — Square of the one-point compactification of `ℚ`. -/
@[pibase topology S000031]
abbrev SquareOnePointRationals : Type := OnePoint ℚ × OnePoint ℚ

end PiBase
