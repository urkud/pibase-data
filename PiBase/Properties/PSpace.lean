module

public import PiBase.Properties.Common

/-!
# P-space (P000147)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every countable intersection of open sets is open. -/
@[pibase topology P000147]
class PSpace (X : Type*) [TopologicalSpace X] : Prop where
  isOpen_iInter : ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → IsOpen (⋂ n, U n)

end PiBase
