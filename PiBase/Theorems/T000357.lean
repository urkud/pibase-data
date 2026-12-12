module

public import Mathlib
public import PiBase.Properties.MarkovMengerSpace
public import PiBase.Properties.MarkovRothbergerSpace

/-!
# T000357: Markov Rothberger ⇒ Markov Menger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Markov Rothberger ⇒ Markov Menger -/
@[pibase topology T000357]
theorem markovMengerSpace_of_markovRothbergerSpace (X : Type*) [TopologicalSpace X]
    [MarkovRothbergerSpace X] :
    MarkovMengerSpace X := by
  obtain ⟨σ, hσ, hw⟩ := MarkovRothbergerSpace.winning (X := X)
  exact ⟨⟨σ, fun n 𝒰 ↦ ⟨(hσ n 𝒰).1, (hσ n 𝒰).2.finite⟩, hw⟩⟩

end PiBase
