module

public import PiBase.Properties.Common

/-!
# Has a $\sigma$-locally finite base (P000054)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The space has a σ-locally finite base. -/
@[pibase topology P000054]
class HasSigmaLocallyFiniteBase (X : Type*) [TopologicalSpace X] : Prop where
  exists_basis : ∃ B : Set (Set X), IsTopologicalBasis B ∧ IsSigma IsLocallyFiniteFamily B

end PiBase
