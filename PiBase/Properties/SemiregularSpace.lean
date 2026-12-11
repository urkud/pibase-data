module

public import PiBase.Properties.Common

/-!
# Semiregular (P000010)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The space has a base of regular open sets, i.e., sets `O` with `interior (closure O) = O`. -/
@[pibase topology P000010]
class SemiregularSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_basis : ∃ B : Set (Set X), IsTopologicalBasis B ∧ ∀ O ∈ B, interior (closure O) = O

end PiBase
