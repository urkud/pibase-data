module

public import Mathlib
public import PiBase.Spaces.Irrationals
public import PiBase.Spaces.MichaelLine

/-!
# Product of Michael line and irrational numbers (S000077)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000077** — Product of the Michael line (S000063) and the irrational numbers
(S000028). -/
@[pibase topology S000077]
abbrev MichaelProduct := MichaelLine × Irrationals

end PiBase
