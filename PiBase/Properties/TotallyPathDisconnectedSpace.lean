module

public import PiBase.Properties.Common

/-!
# Totally path disconnected (P000046)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The only paths are constant. -/
@[pibase topology P000046]
class TotallyPathDisconnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  eq : ∀ (γ : C(unitInterval, X)) (s t), γ s = γ t

end PiBase
