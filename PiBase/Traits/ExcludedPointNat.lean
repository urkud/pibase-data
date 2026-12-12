module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.CountablyInfinite
public import PiBase.Properties.FixedPointProperty
public import PiBase.Spaces.ExcludedPointNat
public import PiBase.Lemmas.ExcludedPoint

/-!
# Traits of `ExcludedPointNat` (S000012)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.ExcludedPointNat

/-- S000012 has P000089. -/
@[pibase_trait]
theorem fixedPointProperty : FixedPointProperty ExcludedPointNat :=
  ExcludedPoint.fixedPointProperty

/-- S000012 has P000090. -/
@[pibase_trait]
theorem alexandrovDiscrete : AlexandrovDiscrete ExcludedPointNat :=
  ExcludedPoint.alexandrovDiscrete

/-- S000012 has P000181. -/
@[pibase_trait]
theorem countablyInfinite : CountablyInfinite ExcludedPointNat where
  toCountable := Countable.of_equiv _ (WithTopology.equiv ℕ _).symm

/-- S000012 has P000203. -/
@[pibase_trait]
theorem almostDiscreteSpace : AlmostDiscreteSpace ExcludedPointNat :=
  ExcludedPoint.almostDiscreteSpace

end PiBase.ExcludedPointNat
