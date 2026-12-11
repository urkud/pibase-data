module

public import PiBase.Properties.Common

/-!
# $k_{\omega,1}$-space (P000098)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- `X` is the union of an increasing sequence of compact subsets `K n`, and its topology is
coherent with this sequence. -/
@[pibase topology P000098]
class KOmega1Space (X : Type*) [TopologicalSpace X] : Prop where
  exists_seq : ∃ K : ℕ → Set X, Monotone K ∧ (∀ n, IsCompact (K n)) ∧ IsCoherentCover (range K)

end PiBase
