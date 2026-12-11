module

public import Mathlib
public import PiBase.Spaces.SorgenfreyLine

/-!
# Sorgenfrey plane (S000076)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000076** — Sorgenfrey plane: the square of the Sorgenfrey line (S000043). -/
@[pibase topology S000076]
abbrev SorgenfreyPlane := SorgenfreyLine × SorgenfreyLine

end PiBase
