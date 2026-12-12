module

public import Mathlib
public import PiBase.Properties.HasGenericPoint

/-!
# T000593: Has a generic point ⇒ Hyperconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a generic point ⇒ Hyperconnected -/
@[pibase topology T000593]
theorem preirreducibleSpace_of_hasGenericPoint (X : Type*) [TopologicalSpace X]
    [HasGenericPoint X] :
    PreirreducibleSpace X := by
  obtain ⟨p, hp⟩ := HasGenericPoint.exists_genericPoint (X := X)
  have : IsIrreducible (univ : Set X) := hp.isIrreducible
  exact ⟨this.isPreirreducible⟩

end PiBase
