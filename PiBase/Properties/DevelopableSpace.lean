module

public import PiBase.Properties.Common

/-!
# Developable (P000110)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- There is a sequence of open covers `𝒰 n` such that the stars of each point form a local
base at that point. -/
@[pibase topology P000110]
class DevelopableSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_development : ∃ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenSetCover (𝒰 n)) ∧
    ∀ x, (𝓝 x).HasBasis (fun _ ↦ True) (fun n ↦ pointStar x (𝒰 n))

end PiBase
