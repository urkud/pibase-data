module

public import Mathlib

/-!
# One-point compactification of $\mathbb Q$ (S000029)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000029** — One-point compactification of `ℚ`. -/
@[pibase topology S000029]
abbrev OnePointRationals : Type := OnePoint ℚ

end PiBase
