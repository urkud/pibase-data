module

public import Mathlib

/-!
# Discrete space of size $2^{\mathfrak c}$ (S000219)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000219** — Discrete space of size `2^𝔠` (modeled by `Set ℝ` with the discrete
topology). -/
@[pibase topology S000219]
abbrev DiscreteSize2c := WithTopology (Set ℝ) ⊥

end PiBase
