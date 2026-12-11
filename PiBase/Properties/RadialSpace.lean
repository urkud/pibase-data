module

public import PiBase.Properties.Common

/-!
# Radial (P000172)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

universe u

/-- If `p ∈ closure A`, then some transfinite sequence in `A` converges to `p`.

The index type lives in the universe of `X`. This is not a restriction: a convergent sequence
indexed by a regular cardinal `κ > #X` is constant on a cofinal set, and then a constant
sequence of length `ω` converges to `p` as well. -/
@[pibase topology P000172]
class RadialSpace (X : Type u) [TopologicalSpace X] : Prop where
  exists_seq : ∀ A : Set X, ∀ p ∈ closure A, ∃ (ι : Type u) (_ : LinearOrder ι)
    (_ : WellFoundedLT ι) (_ : NoMaxOrder ι) (_ : Nonempty ι) (s : ι → X),
    (∀ i, s i ∈ A) ∧ Tendsto s atTop (𝓝 p)

end PiBase
