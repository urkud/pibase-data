module

public import PiBase.Properties.Common

/-!
# Countably tight (P000081)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- If `p ∈ closure A`, then `p ∈ closure D` for some countable `D ⊆ A`. -/
@[pibase topology P000081]
class CountablyTightSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_countable : ∀ A : Set X, ∀ p ∈ closure A, ∃ D ⊆ A, D.Countable ∧ p ∈ closure D

end PiBase
