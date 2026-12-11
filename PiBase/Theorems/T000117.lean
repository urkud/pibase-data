module

public import Mathlib
public import PiBase.Properties.AlephZeroSpace
public import PiBase.Properties.HasCountableKNetwork

/-!
# T000117: Has a countable $k$-network ∧ $T_3$ ⇒ $\aleph_0$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a countable $k$-network ∧ $T_3$ ⇒ $\aleph_0$-space -/
@[pibase topology T000117]
theorem alephZeroSpace_of_hasCountableKNetwork_of_t3Space (X : Type*) [TopologicalSpace X]
    [HasCountableKNetwork X] [T3Space X] :
    AlephZeroSpace X :=
  ⟨⟩

end PiBase
