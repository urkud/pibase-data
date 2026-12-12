module

public import Mathlib
public import PiBase.Properties.HasCountableSpread
public import PiBase.Properties.HereditarilyConnectedSpace

/-!
# T000566: Hereditarily connected ⇒ Has countable spread
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily connected ⇒ Has countable spread -/
@[pibase topology T000566]
theorem hasCountableSpread_of_hereditarilyConnectedSpace (X : Type*) [TopologicalSpace X]
    [HereditarilyConnectedSpace X] :
    HasCountableSpread X := by
  refine ⟨fun D hD => ?_⟩
  have h : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.1
    (HereditarilyConnectedSpace.isPreconnected D)
  have : Subsingleton D := PreconnectedSpace.trivial_of_discrete
  exact (Set.subsingleton_coe D).1 this |>.countable

end PiBase
