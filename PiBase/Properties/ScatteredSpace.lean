module

public import PiBase.Properties.Common

/-!
# Scattered (P000051)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every nonempty subspace has an isolated point. -/
@[pibase topology P000051]
class ScatteredSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_isolated : ∀ S : Set X, S.Nonempty → ∃ x ∈ S, ∃ U, IsOpen U ∧ U ∩ S = {x}

end PiBase
