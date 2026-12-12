module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HasGroupTopology
public import PiBase.Properties.CardinalityEqContinuum
public import PiBase.Properties.ZeroDimensionalSpace
public import PiBase.Spaces.CantorSpace

/-!
# Traits of `CantorSpace` (S000026)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.CantorSpace

/-- S000026 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace CantorSpace :=
  inferInstance

/-- S000026 has P000055. -/
@[pibase_trait]
theorem isCompletelyMetrizableSpace : TopologicalSpace.IsCompletelyMetrizableSpace CantorSpace :=
  inferInstance

/-- S000026 has P000050. -/
@[pibase_trait]
theorem zeroDimensionalSpace : ZeroDimensionalSpace CantorSpace :=
  ⟨isTopologicalBasis_isClopen⟩

/-- S000026 has P000065. -/
@[pibase_trait]
theorem cardinalityEqContinuum : CardinalityEqContinuum CantorSpace :=
  ⟨by simp [CantorSpace]⟩

/-- S000026 has P000087. -/
@[pibase_trait]
theorem hasGroupTopology : HasGroupTopology CantorSpace :=
  ⟨⟨inferInstanceAs (Group (ℕ → Multiplicative Bool)),
    inferInstanceAs (IsTopologicalGroup (ℕ → Multiplicative Bool))⟩⟩

end PiBase.CantorSpace
