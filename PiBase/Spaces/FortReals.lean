module

public import Mathlib
public import PiBase.Spaces.DiscreteReal

/-!
# Fort space on the real numbers (S000154)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000154** — Fort space on the real numbers: the one-point compactification of the
discrete real line (S000003). -/
@[pibase topology S000154]
abbrev FortReals := OnePoint DiscreteReal

end PiBase
