module

public import Mathlib
public import PiBase.Properties.MengerSpace
public import PiBase.Properties.StrategicMengerSpace

/-!
# T000161: Strategic Menger ⇒ Menger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Strategic Menger ⇒ Menger -/
@[pibase topology T000161]
theorem mengerSpace_of_strategicMengerSpace (X : Type*) [TopologicalSpace X]
    [StrategicMengerSpace X] :
    MengerSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨σ, hσ, hwin⟩ := StrategicMengerSpace.winning (X := X)
  exact ⟨fun n ↦ σ n (fun i ↦ 𝒰 i), fun n ↦ hσ n _, hwin 𝒰 h𝒰⟩

end PiBase
