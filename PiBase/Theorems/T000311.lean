module

public import Mathlib
public import PiBase.Properties.HasClosedRetracts

/-!
# T000311: Has closed retracts ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has closed retracts ⇒ $T_1$ -/
@[pibase topology T000311]
theorem t1Space_of_hasClosedRetracts (X : Type*) [TopologicalSpace X] [HasClosedRetracts X] :
    T1Space X := by
  refine ⟨fun x ↦ HasClosedRetracts.isClosed {x} ⟨fun _ ↦ ⟨x, rfl⟩, continuous_const, ?_⟩⟩
  rintro ⟨a, rfl⟩
  rfl


end PiBase
