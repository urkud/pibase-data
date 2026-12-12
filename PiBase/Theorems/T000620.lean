module

public import Mathlib
public import PiBase.Properties.HasCutPoint
public import PiBase.Properties.HereditarilyConnectedSpace

/-!
# T000620: Hereditarily connected ⇒ ¬Has a cut point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily connected ⇒ ¬Has a cut point -/
@[pibase topology T000620]
theorem not_hasCutPoint_of_hereditarilyConnectedSpace (X : Type*) [TopologicalSpace X]
    [HereditarilyConnectedSpace X] :
    ¬HasCutPoint X := by
  rintro ⟨⟨p, hp⟩⟩
  exact hp (HereditarilyConnectedSpace.isPreconnected _)

end PiBase
