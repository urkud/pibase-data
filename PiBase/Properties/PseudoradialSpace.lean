module

public import PiBase.Properties.Common
public import PiBase.Properties.RadialSpace

/-!
# Pseudoradial (P000173)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

universe u

/-- Every radially closed set is closed, where `A` is radially closed if it contains the limits
of all transfinite sequences in `A`. The index types live in the universe of `X`; see
`PiBase.RadialSpace` for why this is not a restriction. -/
@[pibase topology P000173]
class PseudoradialSpace (X : Type u) [TopologicalSpace X] : Prop where
  isClosed : ∀ A : Set X, (∀ (ι : Type u) [LinearOrder ι] [WellFoundedLT ι] [NoMaxOrder ι]
    [Nonempty ι] (s : ι → X) (p : X), (∀ i, s i ∈ A) → Tendsto s atTop (𝓝 p) → p ∈ A) →
    IsClosed A

end PiBase
