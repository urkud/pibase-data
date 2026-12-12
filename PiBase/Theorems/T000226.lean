module

public import Mathlib
public import PiBase.Properties.USSpace

/-!
# T000226: US ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- US ⇒ $T_1$ -/
@[pibase topology T000226]
theorem t1Space_of_usSpace (X : Type*) [TopologicalSpace X] [USSpace X] :
    T1Space X := by
  refine t1Space_iff_specializes_imp_eq.2 fun x y h ↦ ?_
  exact USSpace.eq_of_tendsto (fun _ ↦ x) x y tendsto_const_nhds
    (tendsto_const_pure.mono_right (specializes_iff_pure.1 h))


end PiBase
