module

public import PiBase.Properties.Common

/-!
# Markov $k$-Menger (P000161)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The second player has a Markov winning strategy in the game
$G_{fin}(\mathcal K, \mathcal K)$. -/
@[pibase topology P000161]
class MarkovKMengerSpace (X : Type*) [TopologicalSpace X] : Prop where
  winning : HasMarkovWinningStrategy {𝒰 : Set (Set X) | IsKCover 𝒰} {𝒰 | IsKCover 𝒰} Set.Finite

end PiBase
