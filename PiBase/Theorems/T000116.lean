module

public import Mathlib
public import PiBase.Properties.AlephZeroSpace
public import PiBase.Properties.HasCountableKNetwork

/-!
# T000116: $\aleph_0$-space ⇒ Has a countable $k$-network
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\aleph_0$-space ⇒ Has a countable $k$-network -/
@[pibase topology T000116]
theorem hasCountableKNetwork_of_alephZeroSpace (X : Type*) [TopologicalSpace X] [PiBase.AlephZeroSpace X] :
    PiBase.HasCountableKNetwork X :=
  inferInstance

end PiBase
