module

public import Mathlib

/-!
# Right ray topology on a three-point set (S000187)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000187** — Right ray topology on a three-point set: the Alexandrov (upper-set)
topology on `Fin 3`, with open sets `{∅, {2}, {1,2}, X}`. -/
@[pibase topology S000187]
abbrev RightRayThree := Topology.WithUpperSet (Fin 3)

end PiBase
