module

public import Mathlib
public import PiBase.Spaces.LongRay

/-!
# Product of long ray and continuum power of a closed interval (S000173)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000173** — Product of the long ray (S000038) and the Tychonoff cube `I^I` (S000103). -/
@[pibase topology S000173]
abbrev LongRayTimesTychonoffCube := LongRay × (unitInterval → unitInterval)

end PiBase
