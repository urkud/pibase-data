module

public import Mathlib
public import PiBase.Meta
public import PiBase.Spaces.DoublePointedReals

/-!
# Traits of `DoublePointedReals` (S000054)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DoublePointedReals

/-- S000054 has P000011. -/
@[pibase_trait]
theorem regularSpace : RegularSpace DoublePointedReals :=
  inferInstance

/-- S000054 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology DoublePointedReals :=
  inferInstance

/-- S000054 has P000199. -/
@[pibase_trait]
theorem contractibleSpace : ContractibleSpace DoublePointedReals :=
  inferInstance

end PiBase.DoublePointedReals
