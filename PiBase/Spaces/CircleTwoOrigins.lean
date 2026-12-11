module

public import Mathlib
public import PiBase.Spaces.LineTwoOrigins

/-!
# Circle with two origins (S000209)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000209** — Circle with two origins: the Alexandroff one-point compactification of the
line with two origins (S000083). -/
@[pibase topology S000209]
abbrev CircleTwoOrigins := OnePoint LineTwoOrigins

end PiBase
