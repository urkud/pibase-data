module

public import Mathlib
public import PiBase.Properties.StrategicMengerSpace
public import PiBase.Properties.StrategicRothbergerSpace

/-!
# T000358: Strategically Rothberger ⇒ Strategic Menger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Strategically Rothberger ⇒ Strategic Menger -/
@[pibase topology T000358]
theorem strategicMengerSpace_of_strategicRothbergerSpace (X : Type*) [TopologicalSpace X]
    [StrategicRothbergerSpace X] :
    StrategicMengerSpace X := by
  obtain ⟨σ, hσ, hw⟩ := StrategicRothbergerSpace.winning (X := X)
  exact ⟨⟨σ, fun n h ↦ ⟨(hσ n h).1, (hσ n h).2.finite⟩, hw⟩⟩

end PiBase
