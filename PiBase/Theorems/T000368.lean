module

public import Mathlib
public import PiBase.Properties.KMengerSpace
public import PiBase.Properties.StrategicKMengerSpace

/-!
# T000368: Strategically $k$-Menger ⇒ $k$-Menger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Strategically $k$-Menger ⇒ $k$-Menger -/
@[pibase topology T000368]
theorem kMengerSpace_of_strategicKMengerSpace (X : Type*) [TopologicalSpace X]
    [StrategicKMengerSpace X] :
    KMengerSpace X := by
  obtain ⟨σ, hσ, hw⟩ := StrategicKMengerSpace.winning (X := X)
  exact ⟨fun 𝒰 h𝒰 ↦ ⟨fun n ↦ σ n (fun i ↦ 𝒰 i), fun n ↦ hσ n _, hw 𝒰 h𝒰⟩⟩

end PiBase
