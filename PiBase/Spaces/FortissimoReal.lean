module

public import Mathlib
public import PiBase.Constructors

/-!
# Fortissimo space on $\mathbb R$ (S000022)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000022** — Fortissimo space on `ℝ`: every point other than `0` is isolated
and neighborhoods of `0` are the cocountable sets containing `0`. -/
@[pibase topology S000022]
abbrev FortissimoReal := WithTopology ℝ (fortissimoTopology (0 : ℝ))

end PiBase
