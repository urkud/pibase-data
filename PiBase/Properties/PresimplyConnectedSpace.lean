module

public import PiBase.Properties.Common

/-!
# Simply connected (P000200)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Any two points are connected by a unique homotopy class of paths.

Unlike Mathlib's `SimplyConnectedSpace`, this holds for the empty space. -/
@[pibase topology P000200]
class PresimplyConnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  isEmpty_or : IsEmpty X ∨ SimplyConnectedSpace X

end PiBase
