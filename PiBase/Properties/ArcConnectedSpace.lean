module

public import PiBase.Properties.Common

/-!
# Arc connected (P000095)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Any two distinct points are joined by an arc, i.e., a path that is an embedding. -/
@[pibase topology P000095]
class ArcConnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_arc : ∀ x y : X, x ≠ y → ∃ γ : Path x y, IsEmbedding γ

end PiBase
