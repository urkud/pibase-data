module

public import Mathlib
public import PiBase.Spaces.OrdinalOmega1
public import PiBase.Spaces.OrdinalOmega1Plus1

/-!
# Product $\omega_1\times(\omega_1+1)$ (S000218)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000218** — Product `ω₁ × (ω₁ + 1)`, the product of S000035 and S000036. -/
@[pibase topology S000218]
abbrev ProductOmega1Omega1Plus1 := OrdinalOmega1 × OrdinalOmega1Plus1

end PiBase
