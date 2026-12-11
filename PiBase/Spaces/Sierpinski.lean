module

public import Mathlib
public import PiBase.Constructors

/-!
# Sierpinski space (S000010)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000010** — Sierpiński space: `{0,1}` with open sets `{∅, {0}, X}`,
i.e. the particular point topology with particular point `0`. -/
@[pibase topology S000010]
abbrev Sierpinski := WithTopology (Fin 2) (particularPointTopology (0 : Fin 2))

end PiBase
