module

public import Mathlib
public import PiBase.Properties.HasGenericPoint

/-!
# T000592: Has a generic point ⇒ Separable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a generic point ⇒ Separable -/
@[pibase topology T000592]
theorem separableSpace_of_hasGenericPoint (X : Type*) [TopologicalSpace X] [HasGenericPoint X] :
    TopologicalSpace.SeparableSpace X := by
  obtain ⟨p, hp⟩ := HasGenericPoint.exists_genericPoint (X := X)
  exact ⟨⟨{p}, countable_singleton p, dense_iff_closure_eq.2 hp⟩⟩

end PiBase
