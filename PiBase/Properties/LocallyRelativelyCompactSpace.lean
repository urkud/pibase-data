module

public import PiBase.Properties.Common

/-!
# Locally relatively compact (P000024)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Each point has a local base of neighborhoods with compact closure. -/
@[pibase topology P000024]
class LocallyRelativelyCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  hasBasis : ∀ x : X, (𝓝 x).HasBasis (fun s ↦ s ∈ 𝓝 x ∧ IsCompact (closure s)) id

end PiBase
