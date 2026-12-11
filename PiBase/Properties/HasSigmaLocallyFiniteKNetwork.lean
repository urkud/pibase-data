module

public import PiBase.Properties.Common

/-!
# Has a $\sigma$-locally finite $k$-network (P000118)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The space has a σ-locally finite $k$-network. -/
@[pibase topology P000118]
class HasSigmaLocallyFiniteKNetwork (X : Type*) [TopologicalSpace X] : Prop where
  exists_kNetwork : ∃ 𝒩 : Set (Set X), IsKNetwork 𝒩 ∧ IsSigma IsLocallyFiniteFamily 𝒩

end PiBase
