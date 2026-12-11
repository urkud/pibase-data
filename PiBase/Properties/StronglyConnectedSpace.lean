module

public import PiBase.Properties.Common

/-!
# Strongly connected (P000060)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every continuous real-valued function is constant. -/
@[pibase topology P000060]
class StronglyConnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  eq : ∀ (f : C(X, ℝ)) (x y : X), f x = f y

end PiBase
