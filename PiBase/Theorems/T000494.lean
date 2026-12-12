module

public import Mathlib
public import PiBase.Lemmas.Ordinal
public import PiBase.Properties.OrdinalSpace
public import PiBase.Properties.SequentiallyDiscreteSpace

/-!
# T000494: Ordinal space ∧ Sequentially discrete ⇒ Discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ordinal space ∧ Sequentially discrete ⇒ Discrete -/
@[pibase topology T000494]
theorem discreteTopology_of_ordinalSpace_of_sequentiallyDiscreteSpace (X : Type*)
    [TopologicalSpace X] [OrdinalSpace X] [SequentiallyDiscreteSpace X] :
    DiscreteTopology X := by
  obtain ⟨lo, hwf, hot⟩ := OrdinalSpace.exists_order (X := X)
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  by_contra hx
  obtain ⟨u, hu, -, w, -, hw⟩ := exists_strictMono_tendsto_of_not_isOpen_singleton hx
  obtain ⟨y, hy⟩ := SequentiallyDiscreteSpace.eventually_eq u w hw
  obtain ⟨N, hN⟩ := eventually_atTop.mp hy
  exact absurd ((hN (N + 1) (by omega)).trans (hN N le_rfl).symm) (hu (Nat.lt_succ_self N)).ne'

end PiBase
