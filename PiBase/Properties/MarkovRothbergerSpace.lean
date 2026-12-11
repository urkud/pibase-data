module

public import PiBase.Properties.Common

/-!
# Markov Rothberger (P000152)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The second player has a Markov winning strategy in the Rothberger game
$G_1(\mathcal O, \mathcal O)$. -/
@[pibase topology P000152]
class MarkovRothbergerSpace (X : Type*) [TopologicalSpace X] : Prop where
  winning : HasMarkovWinningStrategy {𝒰 : Set (Set X) | IsOpenSetCover 𝒰}
    {𝒰 | IsOpenSetCover 𝒰} Set.Subsingleton

end PiBase
