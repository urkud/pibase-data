module

public import Mathlib
public import PiBase.Properties.StrategicKMengerSpace
public import PiBase.Properties.StrategicKRothbergerSpace

/-!
# T000371: Strategically $k$-Rothberger ⇒ Strategically $k$-Menger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Strategically $k$-Rothberger ⇒ Strategically $k$-Menger -/
@[pibase topology T000371]
theorem strategicKMengerSpace_of_strategicKRothbergerSpace (X : Type*) [TopologicalSpace X]
    [StrategicKRothbergerSpace X] :
    StrategicKMengerSpace X := by
  obtain ⟨σ, hσ, hw⟩ := StrategicKRothbergerSpace.winning (X := X)
  exact ⟨⟨σ, fun n h ↦ ⟨(hσ n h).1, (hσ n h).2.finite⟩, hw⟩⟩

end PiBase
