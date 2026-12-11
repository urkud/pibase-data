module

public import Mathlib
public import PiBase.Spaces.Sierpinski

/-!
# Sum of singleton and Sierpinski space (S000188)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000188** — `{0,1,2}` with topology `{∅, {0}, {1}, {0,1}, {1,2}, X}`,
the topological sum of the singleton (S000162) and Sierpiński space (S000010). -/
@[pibase topology S000188]
abbrev SingletonPlusSierpinski := Unit ⊕ Sierpinski

end PiBase
