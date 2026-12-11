module

public import Mathlib
public import PiBase.Spaces.OrdinalOmega1

/-!
# Product of the first-uncountable ordinal with the continuum-power of (S000104)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000104** — Product of `ω₁` (S000035) with the Tychonoff cube `I^I` (S000103). -/
@[pibase topology S000104]
abbrev OrdinalOmega1TimesTychonoffCube :=
  OrdinalOmega1 × (unitInterval → unitInterval)

end PiBase
