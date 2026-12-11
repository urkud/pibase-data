module

public import PiBase.Properties.Common

/-!
# Has a $\sigma$-locally finite network (P000117)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The space has a σ-locally finite network. -/
@[pibase topology P000117]
class HasSigmaLocallyFiniteNetwork (X : Type*) [TopologicalSpace X] : Prop where
  exists_network : ∃ 𝒩 : Set (Set X), IsNetwork 𝒩 ∧ IsSigma IsLocallyFiniteFamily 𝒩

end PiBase
