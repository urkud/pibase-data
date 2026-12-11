module

public import PiBase.Properties.Common

/-!
# Pseudocompact (P000022)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every continuous real-valued function is bounded. -/
@[pibase topology P000022]
class PseudocompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  bounded : ∀ f : C(X, ℝ), ∃ C, ∀ x, |f x| ≤ C

end PiBase
