module

public import Mathlib
public import PiBase.Spaces.IndiscreteTwoPoint

/-!
# Sum of singleton and two-point indiscrete space (S000164)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000164** — `{a,b,c}` with topology `{∅, {a,b}, {c}, X}`,
the topological sum of the singleton (S000162) and the indiscrete two-point space (S000004). -/
@[pibase topology S000164]
abbrev SingletonPlusIndiscreteTwo := Unit ⊕ IndiscreteTwoPoint

end PiBase
