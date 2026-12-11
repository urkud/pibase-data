module

public import PiBase.Properties.Common

/-!
# Strategic Menger (P000069)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The second player has a winning strategy in the Menger game. -/
@[pibase topology P000069]
class StrategicMengerSpace (X : Type*) [TopologicalSpace X] : Prop where
  winning : HasWinningStrategy {𝒰 : Set (Set X) | IsOpenSetCover 𝒰} {𝒰 | IsOpenSetCover 𝒰}
    Set.Finite

end PiBase
