module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties
public import PiBase.Spaces.IndiscreteTwoPoint

/-!
# Traits of `IndiscreteTwoPoint` (S000004)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase.IndiscreteTwoPoint

/-- S000004 has P000125. -/
@[pibase_trait]
theorem nontrivial : Nontrivial IndiscreteTwoPoint :=
  inferInstance

/-- S000004 has P000129. -/
@[pibase_trait]
theorem indiscreteTopology : IndiscreteTopology IndiscreteTwoPoint :=
  inferInstance

/-- S000004 has P000175 false. -/
@[pibase_trait]
theorem not_cardinalityGeThree : ¬CardinalityGeThree IndiscreteTwoPoint := by
  rintro ⟨h⟩
  rw [mk_congr (WithTopology.equiv (Fin 2) ⊤)] at h
  simp at h
  norm_num at h

end PiBase.IndiscreteTwoPoint
