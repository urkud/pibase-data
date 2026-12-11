module

public import Mathlib
public import PiBase.Spaces.IndiscreteTwoPoint

/-!
# Sum of a pair of two-point indiscrete spaces (S000184)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000184** — `{0,1,2,3}` with topology `{∅, {0,1}, {2,3}, X}`,
the topological sum of two indiscrete two-point spaces (S000004). -/
@[pibase topology S000184]
abbrev SumTwoIndiscreteTwo := IndiscreteTwoPoint ⊕ IndiscreteTwoPoint

end PiBase
