module

public import PiBase.Properties.Common

/-!
# $k_2$-Hausdorff (P000171)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

universe u

/-- For any two continuous maps `f g : K → X` from a compact Hausdorff space, the set where they
agree is closed. As for `CompactlyGeneratedSpace`, `K` ranges over the universe of `X`. -/
@[pibase topology P000171]
class K2HausdorffSpace (X : Type u) [TopologicalSpace X] : Prop where
  isClosed_eqLocus : ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (f g : C(K, X)), IsClosed {k | f k = g k}

end PiBase
