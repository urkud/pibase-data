module

public import PiBase.Properties.Common

/-!
# Injectively path connected (P000038)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Any two distinct points are joined by an injective path. -/
@[pibase topology P000038]
class InjectivelyPathConnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_path : ∀ x y : X, x ≠ y → ∃ γ : Path x y, Function.Injective γ

end PiBase
