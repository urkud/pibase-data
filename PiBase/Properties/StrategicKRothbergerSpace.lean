module

public import PiBase.Properties.Common

/-!
# Strategically $k$-Rothberger (P000157)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The second player has a winning strategy in the game $G_1(\mathcal K, \mathcal K)$. -/
@[pibase topology P000157]
class StrategicKRothbergerSpace (X : Type*) [TopologicalSpace X] : Prop where
  winning : HasWinningStrategy {𝒰 : Set (Set X) | IsKCover 𝒰} {𝒰 | IsKCover 𝒰}
    Set.Subsingleton

end PiBase
