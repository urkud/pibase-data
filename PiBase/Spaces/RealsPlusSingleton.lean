module

public import Mathlib

/-!
# Disjoint union of the reals and a singleton (S000198)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000198** — Disjoint union of the reals (S000025) and a singleton (S000162). -/
@[pibase topology S000198]
abbrev RealsPlusSingleton := ℝ ⊕ Unit

end PiBase
