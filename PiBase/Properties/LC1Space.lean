module

public import PiBase.Properties.Common

/-!
# $LC^1$ (P000232)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $X$ is locally $0$-connected and locally $1$-connected: every neighborhood `N` of `x` contains
a neighborhood `U` of `x` such that every map `S^k → N` (`k ≤ 1`) with values in `U` is
null-homotopic in `N`. -/
@[pibase topology P000232]
class LC1Space (X : Type*) [TopologicalSpace X] : Prop where
  exists_nhds : ∀ x : X, ∀ N ∈ 𝓝 x, ∃ U ∈ 𝓝 x, U ⊆ N ∧
    ∀ k ≤ 1, ∀ f : C(Sphere k, N), (∀ s, (f s : X) ∈ U) → f.Nullhomotopic

end PiBase
