module

public import PiBase.Properties.Common

/-!
# Markov $k$-Rothberger (P000158)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The second player has a Markov winning strategy in the game $G_1(\mathcal K, \mathcal K)$. -/
@[pibase topology P000158]
class MarkovKRothbergerSpace (X : Type*) [TopologicalSpace X] : Prop where
  winning : HasMarkovWinningStrategy {𝒰 : Set (Set X) | IsKCover 𝒰} {𝒰 | IsKCover 𝒰}
    Set.Subsingleton

end PiBase
