module

public import PiBase.Properties.Common

/-!
# Markov Menger (P000070)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The second player has a Markov winning strategy in the Menger game. -/
@[pibase topology P000070]
class MarkovMengerSpace (X : Type*) [TopologicalSpace X] : Prop where
  winning : HasMarkovWinningStrategy {𝒰 : Set (Set X) | IsOpenSetCover 𝒰}
    {𝒰 | IsOpenSetCover 𝒰} Set.Finite

end PiBase
