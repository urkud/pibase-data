module

public import Mathlib
public import PiBase.Properties.HereditarilySeparableSpace

/-!
# T000440: Hereditarily separable ⇒ Separable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily separable ⇒ Separable -/
@[pibase topology T000440]
theorem separableSpace_of_hereditarilySeparableSpace (X : Type*) [TopologicalSpace X]
    [HereditarilySeparableSpace X] :
    TopologicalSpace.SeparableSpace X := by
  have := HereditarilySeparableSpace.separableSpace (X := X) univ
  exact isSeparable_univ_iff.1 (IsSeparable.of_subtype univ)

end PiBase
