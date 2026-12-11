module

public import Mathlib
public import PiBase.Spaces.Common.BoxProductOmegaPlus

/-!
# Rudin's Dowker space (S000138)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000138** — Rudin's Dowker space: the subspace of the box product `∏ₙ (ω_{n+1}+1)`
consisting of the functions `f` such that, for some `i`, `ω < cf(f(n)) < ω_i` for all `n`. -/
@[pibase topology S000138]
abbrev RudinDowker :=
  {f : BoxProductOmegaPlus // ∃ i : ℕ, ∀ n,
    Cardinal.aleph0 < (f.ofTopology n).val.cof ∧ (f.ofTopology n).val.cof < Cardinal.aleph i}

end PiBase
