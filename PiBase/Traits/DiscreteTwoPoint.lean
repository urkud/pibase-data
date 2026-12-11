module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties
public import PiBase.Spaces.DiscreteTwoPoint

/-!
# Traits of `DiscreteTwoPoint` (S000001)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DiscreteTwoPoint

/-- S000001 has P000052. -/
@[pibase_trait]
theorem discreteTopology : DiscreteTopology DiscreteTwoPoint :=
  inferInstance

/-- S000001 has P000125. -/
@[pibase_trait]
theorem nontrivial : Nontrivial DiscreteTwoPoint :=
  inferInstance

/-- S000001 has P000175 false. -/
@[pibase_trait]
theorem not_cardinalityGeThree : ¬CardinalityGeThree DiscreteTwoPoint := by
  rintro ⟨h⟩
  simp [DiscreteTwoPoint] at h
  norm_num at h

end PiBase.DiscreteTwoPoint
