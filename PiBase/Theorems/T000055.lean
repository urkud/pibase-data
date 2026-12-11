module

public import Mathlib
public import PiBase.Properties.CosmicSpace
public import PiBase.Properties.HasCountableNetwork

/-!
# T000055: Cosmic ⇒ Has a countable network
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Cosmic ⇒ Has a countable network -/
@[pibase topology T000055]
theorem hasCountableNetwork_of_cosmicSpace (X : Type*) [TopologicalSpace X] [PiBase.CosmicSpace X] :
    PiBase.HasCountableNetwork X :=
  inferInstance

end PiBase
