module

public import Mathlib
public import PiBase.Properties.K1HausdorffSpace

/-!
# T000228: $T_2$ ⇒ $k_1$-Hausdorff
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_2$ ⇒ $k_1$-Hausdorff -/
@[pibase topology T000228]
theorem k1HausdorffSpace_of_t2Space (X : Type*) [TopologicalSpace X] [T2Space X] :
    K1HausdorffSpace X := by
  exact ⟨fun K _ ↦ isClosed_eq continuous_subtypeVal.fst continuous_subtypeVal.snd⟩


end PiBase
