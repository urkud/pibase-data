module

public import Mathlib

/-!
# The Empty Space (S000163)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000163** — The empty space. -/
@[pibase topology S000163]
abbrev EmptySpace := Empty

end PiBase
