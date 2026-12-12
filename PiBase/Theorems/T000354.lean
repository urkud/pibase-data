module

public import Mathlib
public import PiBase.Properties.MarkovRothbergerSpace
public import PiBase.Properties.StrategicRothbergerSpace

/-!
# T000354: Markov Rothberger ⇒ Strategically Rothberger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Markov Rothberger ⇒ Strategically Rothberger -/
@[pibase topology T000354]
theorem strategicRothbergerSpace_of_markovRothbergerSpace (X : Type*) [TopologicalSpace X]
    [MarkovRothbergerSpace X] :
    StrategicRothbergerSpace X := by
  obtain ⟨σ, hσ, hw⟩ := MarkovRothbergerSpace.winning (X := X)
  exact ⟨⟨fun n h ↦ σ n (h (Fin.last n)), fun n h ↦ hσ n _, fun 𝒰 h𝒰 ↦ by
    simpa using hw 𝒰 h𝒰⟩⟩

end PiBase
