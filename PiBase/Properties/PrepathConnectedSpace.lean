module

public import PiBase.Properties.Common

/-!
# Path connected (P000037)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Any two points are joined by a path.

Unlike Mathlib's `PathConnectedSpace`, this holds for the empty space. -/
@[pibase topology P000037]
class PrepathConnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  joined : ∀ x y : X, Joined x y

end PiBase
