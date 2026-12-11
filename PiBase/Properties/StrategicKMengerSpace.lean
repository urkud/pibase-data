module

public import PiBase.Properties.Common

/-!
# Strategically $k$-Menger (P000160)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The second player has a winning strategy in the game $G_{fin}(\mathcal K, \mathcal K)$. -/
@[pibase topology P000160]
class StrategicKMengerSpace (X : Type*) [TopologicalSpace X] : Prop where
  winning : HasWinningStrategy {𝒰 : Set (Set X) | IsKCover 𝒰} {𝒰 | IsKCover 𝒰} Set.Finite

end PiBase
