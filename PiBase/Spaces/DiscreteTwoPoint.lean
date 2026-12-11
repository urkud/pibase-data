module

public import Mathlib

/-!
# `DiscreteTwoPoint`

An auxiliary construction shared by several spaces.
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000001** — Discrete topology on `{0,1}`.
The two-point set `Fin 2` carries the discrete topology. -/
@[pibase topology S000001]
abbrev DiscreteTwoPoint : Type := Fin 2

end PiBase
