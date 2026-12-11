module

public import PiBase.Properties.Common

/-!
# Basically disconnected (P000085)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The closure of every cozero set is open. -/
@[pibase topology P000085]
class BasicallyDisconnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  isOpen_closure : ∀ f : C(X, ℝ), IsOpen (closure {x | 0 < f x})

end PiBase
