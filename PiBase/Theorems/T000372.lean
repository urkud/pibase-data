module

public import Mathlib
public import PiBase.Properties.MarkovKMengerSpace
public import PiBase.Properties.MarkovKRothbergerSpace

/-!
# T000372: Markov $k$-Rothberger ⇒ Markov $k$-Menger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Markov $k$-Rothberger ⇒ Markov $k$-Menger -/
@[pibase topology T000372]
theorem markovKMengerSpace_of_markovKRothbergerSpace (X : Type*) [TopologicalSpace X]
    [MarkovKRothbergerSpace X] :
    MarkovKMengerSpace X := by
  obtain ⟨σ, hσ, hw⟩ := MarkovKRothbergerSpace.winning (X := X)
  exact ⟨⟨σ, fun n 𝒰 ↦ ⟨(hσ n 𝒰).1, (hσ n 𝒰).2.finite⟩, hw⟩⟩

end PiBase
