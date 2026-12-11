module

public import PiBase.Properties.Common

/-!
# $k_1$-Hausdorff (P000170)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The diagonal meets every compact subspace `K` of `X × X` in a closed subset of `K`. -/
@[pibase topology P000170]
class K1HausdorffSpace (X : Type*) [TopologicalSpace X] : Prop where
  isClosed : ∀ K : Set (X × X), IsCompact K → IsClosed {p : K | (p : X × X).1 = (p : X × X).2}

end PiBase
