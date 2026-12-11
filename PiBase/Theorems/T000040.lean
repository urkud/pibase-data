module

public import Mathlib
public import PiBase.Properties.PrepathConnectedSpace

/-!
# T000040: Path connected ⇒ Connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Path connected ⇒ Connected -/
@[pibase topology T000040]
theorem preconnectedSpace_of_prepathConnectedSpace (X : Type*) [TopologicalSpace X]
    [PrepathConnectedSpace X] :
    PreconnectedSpace X := by
  cases isEmpty_or_nonempty X
  · infer_instance
  · have : PathConnectedSpace X := ⟨‹_›, PrepathConnectedSpace.joined⟩
    infer_instance

end PiBase
