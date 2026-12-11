module

public import Mathlib
public import PiBase.Spaces.CocountableReal
public import PiBase.Spaces.IndiscreteTwoPoint

/-!
# Double pointed cocountable topology on $\mathbb R$ (S000018)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000018** — Double pointed cocountable topology on `ℝ`:
the product of S000017 (cocountable `ℝ`) and S000004 (indiscrete two-point space). -/
@[pibase topology S000018]
abbrev DoublePointedCocountableReal : Type := CocountableReal × IndiscreteTwoPoint

end PiBase
