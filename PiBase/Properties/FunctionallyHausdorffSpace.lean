module

public import PiBase.Properties.Common

/-!
# Functionally Hausdorff (P000009)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Any two distinct points are separated by a continuous function to `[0, 1]`. -/
@[pibase topology P000009]
class FunctionallyHausdorffSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_continuousMap : ∀ a b : X, a ≠ b → ∃ f : C(X, unitInterval), f a = 0 ∧ f b = 1

end PiBase
