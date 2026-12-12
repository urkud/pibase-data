module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.CountablyInfinite
public import PiBase.Properties.OrderableSpace
public import PiBase.Properties.HasGroupTopology
public import PiBase.Spaces.RationalNumbers

/-!
# Traits of `RationalNumbers` (S000027)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.RationalNumbers

/-- S000027 has P000023 false. -/
@[pibase_trait]
theorem not_weaklyLocallyCompactSpace : ¬WeaklyLocallyCompactSpace RationalNumbers := by
  intro
  obtain ⟨s, hs, hx⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds (0 : ℚ)
  rw [← mem_interior_iff_mem_nhds, Rat.interior_compact_eq_empty hs] at hx
  exact hx

/-- S000027 has P000087. -/
@[pibase_trait]
theorem hasGroupTopology : HasGroupTopology RationalNumbers :=
  ⟨(inferInstance : Group (Multiplicative ℚ)),
    (inferInstance : IsTopologicalGroup (Multiplicative ℚ))⟩

/-- S000027 has P000133. -/
@[pibase_trait]
theorem orderableSpace : OrderableSpace RationalNumbers :=
  ⟨inferInstance, inferInstance⟩

/-- S000027 has P000181. -/
@[pibase_trait]
theorem countablyInfinite : CountablyInfinite RationalNumbers := {}

end PiBase.RationalNumbers
