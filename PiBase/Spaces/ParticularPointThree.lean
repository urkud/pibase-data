module

public import Mathlib
public import PiBase.Constructors

/-!
# Particular point topology on a three-point set (S000007)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000007** — Particular point topology on a three-point set (`p = 0`). -/
@[pibase topology S000007]
abbrev ParticularPointThree := WithTopology (Fin 3) (particularPointTopology (0 : Fin 3))

end PiBase
