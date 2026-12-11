module

public import PiBase.Properties.Common

/-!
# Ultraconnected (P000040)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Any two nonempty closed sets intersect. -/
@[pibase topology P000040]
class UltraconnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  inter_nonempty : ∀ A B : Set X, IsClosed A → IsClosed B → A.Nonempty → B.Nonempty →
    (A ∩ B).Nonempty

end PiBase
