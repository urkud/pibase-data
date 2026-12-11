module

public import Mathlib
public import PiBase.Properties.DevelopableSpace
public import PiBase.Properties.MooreSpace

/-!
# T000717: Developable ∧ $T_3$ ⇒ Moore space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Developable ∧ $T_3$ ⇒ Moore space -/
@[pibase topology T000717]
theorem mooreSpace_of_developableSpace_of_t3Space (X : Type*) [TopologicalSpace X]
    [DevelopableSpace X] [T3Space X] :
    MooreSpace X :=
  ⟨⟩

end PiBase
