module

public import Mathlib

/-!
# The Singleton (S000162)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000162** — The singleton space `{x}`. -/
@[pibase topology S000162]
abbrev Singleton := Unit

end PiBase
