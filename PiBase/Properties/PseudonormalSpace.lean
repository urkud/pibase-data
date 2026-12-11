module

public import PiBase.Properties.Common

/-!
# Pseudonormal (P000165)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every countable closed set has arbitrarily small closed neighborhoods. -/
@[pibase topology P000165]
class PseudonormalSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_open : ∀ H U : Set X, H.Countable → IsClosed H → IsOpen U → H ⊆ U →
    ∃ V, IsOpen V ∧ H ⊆ V ∧ closure V ⊆ U

end PiBase
