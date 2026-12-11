module

public import PiBase.Properties.Common

/-!
# Strategically Rothberger (P000151)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The second player has a winning strategy in the Rothberger game
$G_1(\mathcal O, \mathcal O)$. -/
@[pibase topology P000151]
class StrategicRothbergerSpace (X : Type*) [TopologicalSpace X] : Prop where
  winning : HasWinningStrategy {𝒰 : Set (Set X) | IsOpenSetCover 𝒰} {𝒰 | IsOpenSetCover 𝒰}
    Set.Subsingleton

end PiBase
