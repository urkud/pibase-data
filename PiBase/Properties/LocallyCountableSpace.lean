module

public import PiBase.Properties.Common

/-!
# Locally countable (P000093)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The space has a base of countable open sets. -/
@[pibase topology P000093]
class LocallyCountableSpace (X : Type*) [TopologicalSpace X] : Prop where
  isTopologicalBasis : IsTopologicalBasis {U : Set X | IsOpen U ∧ U.Countable}

end PiBase
