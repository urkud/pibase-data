module

public import Mathlib
public import PiBase.Properties.CardinalityLtContinuum

/-!
# T000067: Countable ⇒ Cardinality $\lt\mathfrak c$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- Countable ⇒ Cardinality $\lt\mathfrak c$ -/
@[pibase topology T000067]
theorem cardinalityLtContinuum_of_countable (X : Type*) [TopologicalSpace X] [Countable X] :
    CardinalityLtContinuum X :=
  ⟨(mk_le_aleph0 (α := X)).trans_lt aleph0_lt_continuum⟩

end PiBase
