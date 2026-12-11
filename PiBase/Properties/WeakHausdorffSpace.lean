module

public import PiBase.Properties.Common

/-!
# Weak Hausdorff (P000143)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

universe u

/-- The image of every continuous map from a compact Hausdorff space is closed.

π-Base quantifies over compact Hausdorff spaces of any size. It is enough to consider those in
the universe of `X`: if `f : K → X`, choose `D ⊆ K` meeting each nonempty fiber once; then
`closure D` is compact Hausdorff, has the same image, and has cardinality at most `2 ^ 2 ^ #X`. -/
@[pibase topology P000143]
class WeakHausdorffSpace (X : Type u) [TopologicalSpace X] : Prop where
  isClosed_range : ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : C(K, X)),
    IsClosed (range f)

end PiBase
