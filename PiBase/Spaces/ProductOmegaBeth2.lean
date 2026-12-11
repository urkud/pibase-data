module

public import Mathlib

/-!
# Product topology on $\omega^{2^\mathfrak{c}}$ (S000222)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000222** — Product topology on `ω^{2^𝔠}`: the product of `2^𝔠`-many copies of the
discrete space `ω` (S000002), modeled by indexing over `Set ℝ`. -/
@[pibase topology S000222]
abbrev ProductOmegaBeth2 := Set ℝ → ℕ

end PiBase
