module

public import Mathlib
public import PiBase.Properties.MarkovKMengerSpace
public import PiBase.Properties.StrategicKMengerSpace

/-!
# T000367: Markov $k$-Menger ⇒ Strategically $k$-Menger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Markov $k$-Menger ⇒ Strategically $k$-Menger -/
@[pibase topology T000367]
theorem strategicKMengerSpace_of_markovKMengerSpace (X : Type*) [TopologicalSpace X]
    [MarkovKMengerSpace X] :
    StrategicKMengerSpace X := by
  obtain ⟨σ, hσ, hw⟩ := MarkovKMengerSpace.winning (X := X)
  exact ⟨⟨fun n h ↦ σ n (h (Fin.last n)), fun n h ↦ hσ n _, fun 𝒰 h𝒰 ↦ by
    simpa using hw 𝒰 h𝒰⟩⟩

end PiBase
