module

public import PiBase.Properties.Common

/-!
# Ultranormal (P000218)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Any two disjoint closed sets are contained in disjoint clopen sets. -/
@[pibase topology P000218]
class UltranormalSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_clopen : ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
    ∃ U V : Set X, IsClopen U ∧ IsClopen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

end PiBase
