module

public import PiBase.Properties.Common

/-!
# Monotonically normal (P000109)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A Hausdorff space with a monotone normality operator. -/
@[pibase topology P000109]
class MonotonicallyNormalSpace (X : Type*) [TopologicalSpace X] : Prop extends T2Space X where
  exists_operator : ∃ G : Set X → Set X → Set X,
    (∀ A B, IsClosed A → IsClosed B → Disjoint A B →
      IsOpen (G A B) ∧ A ⊆ G A B ∧ closure (G A B) ⊆ Bᶜ) ∧
    ∀ A B A' B', IsClosed A → IsClosed B → Disjoint A B → IsClosed A' → IsClosed B' →
      Disjoint A' B' → A ⊆ A' → B' ⊆ B → G A B ⊆ G A' B'

end PiBase
