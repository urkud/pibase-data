module

public import Mathlib
public import PiBase.Properties.MarkovKRothbergerSpace
public import PiBase.Properties.StrategicKRothbergerSpace

/-!
# T000365: Markov $k$-Rothberger ⇒ Strategically $k$-Rothberger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Markov $k$-Rothberger ⇒ Strategically $k$-Rothberger -/
@[pibase topology T000365]
theorem strategicKRothbergerSpace_of_markovKRothbergerSpace (X : Type*) [TopologicalSpace X]
    [MarkovKRothbergerSpace X] :
    StrategicKRothbergerSpace X := by
  obtain ⟨σ, hσ, hw⟩ := MarkovKRothbergerSpace.winning (X := X)
  exact ⟨⟨fun n h ↦ σ n (h (Fin.last n)), fun n h ↦ hσ n _, fun 𝒰 h𝒰 ↦ by
    simpa using hw 𝒰 h𝒰⟩⟩

end PiBase
