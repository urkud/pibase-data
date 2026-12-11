module

public import PiBase.Properties.Common

/-!
# $k_{\omega,3}$-space (P000092)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- `X` is the union of an increasing sequence of compact Hausdorff subsets `K n`, and its topology
is coherent with this sequence. -/
@[pibase topology P000092]
class KOmega3Space (X : Type*) [TopologicalSpace X] : Prop where
  exists_seq : ∃ K : ℕ → Set X, Monotone K ∧ (∀ n, IsCompact (K n) ∧ T2Space (K n)) ∧
    IsCoherentCover (range K)

end PiBase
