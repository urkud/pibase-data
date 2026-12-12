module

public import Mathlib
public import PiBase.Properties.CardinalityLtContinuum
public import PiBase.Properties.HasClosedDiscreteSubsetOfSizeContinuum

/-!
# T000834: Has a discrete closed subset of size $\mathfrak c$ ⇒ ¬Cardinality $\lt\mathfrak c$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a discrete closed subset of size $\mathfrak c$ ⇒ ¬Cardinality $\lt\mathfrak c$

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T834/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000834]
theorem not_cardinalityLtContinuum_of_hasClosedDiscreteSubsetOfSizeContinuum (X : Type*)
    [TopologicalSpace X] [HasClosedDiscreteSubsetOfSizeContinuum X] :
    ¬CardinalityLtContinuum X := by
  intro h'
  obtain ⟨s, -, -, hs⟩ := HasClosedDiscreteSubsetOfSizeContinuum.exists_set (X := X)
  have h0 := h'.lt
  rw [← hs] at h0
  exact absurd h0 (not_lt.mpr (Cardinal.mk_set_le s))

end PiBase
