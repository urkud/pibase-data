module

public import Mathlib
public import PiBase.Spaces.MetricFan

/-!
# One-point compactification of the metric fan (S000185)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000185** — One-point compactification of the metric fan (S000202). -/
@[pibase topology S000185]
abbrev OnePointMetricFan := OnePoint MetricFan

end PiBase
