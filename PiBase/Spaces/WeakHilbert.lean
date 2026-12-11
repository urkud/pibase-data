module

public import Mathlib

/-!
# Weak topology on separable Hilbert space (S000021)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal
open scoped Classical

/-- **S000021** — Weak topology on a separable Hilbert space: the space `ℓ²` of
square-summable real sequences with the weak topology. -/
@[pibase topology S000021]
abbrev WeakHilbert := WeakSpace ℝ (lp (fun _ : ℕ => ℝ) 2)

end PiBase
