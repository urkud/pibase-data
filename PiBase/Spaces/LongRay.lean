module

public import Mathlib
public import PiBase.Spaces.OrdinalOmega1

/-!
# Long ray (S000038)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000038** — Long ray: the lexicographic order topology on `ω₁ × [0,1)`. -/
@[pibase topology S000038]
abbrev LongRay := OrdinalOmega1 ×ₗ (Set.Ico (0 : ℝ) 1)

instance : TopologicalSpace LongRay := Preorder.topology LongRay

end PiBase
