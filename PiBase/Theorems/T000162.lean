module

public import Mathlib
public import PiBase.Properties.MarkovMengerSpace
public import PiBase.Properties.TwoMarkovMengerSpace

/-!
# T000162: Markov Menger ⇒ 2-Markov Menger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Markov Menger ⇒ 2-Markov Menger -/
@[pibase topology T000162]
theorem twoMarkovMengerSpace_of_markovMengerSpace (X : Type*) [TopologicalSpace X]
    [MarkovMengerSpace X] :
    TwoMarkovMengerSpace X := by
  obtain ⟨σ, hσ, hwin⟩ := MarkovMengerSpace.winning (X := X)
  exact ⟨⟨fun n _ 𝒰 ↦ σ n 𝒰, fun n _ 𝒰 ↦ hσ n 𝒰, hwin⟩⟩

end PiBase
