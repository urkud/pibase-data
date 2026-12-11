module

public import Mathlib
public import PiBase.Properties.CosmicSpace
public import PiBase.Properties.HasCountableNetwork

/-!
# T000061: Has a countable network ∧ $T_3$ ⇒ Cosmic
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a countable network ∧ $T_3$ ⇒ Cosmic -/
@[pibase topology T000061]
theorem cosmicSpace_of_hasCountableNetwork_of_t3Space (X : Type*) [TopologicalSpace X]
    [HasCountableNetwork X] [T3Space X] :
    CosmicSpace X :=
  ⟨⟩

end PiBase
