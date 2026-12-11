module

public import PiBase.Properties.Common

/-!
# Shrinking (P000193)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

universe u

/-- Every open cover `U` has a shrinking: an open cover `V` with `closure (V i) ⊆ U i`.

The index type lives in the universe of `X`; this is not a restriction, since the shrinking
can be chosen to depend only on the set `U i`. -/
@[pibase topology P000193]
class ShrinkingSpace (X : Type u) [TopologicalSpace X] : Prop where
  exists_shrinking : ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) → ⋃ i, U i = univ →
    ∃ V : ι → Set X, (∀ i, IsOpen (V i) ∧ closure (V i) ⊆ U i) ∧ ⋃ i, V i = univ

end PiBase
