module

public import Mathlib
public import PiBase.Properties.AnticompactSpace

/-!
# T000303: Anticompact ∧ Compact ⇒ Finite
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Anticompact ∧ Compact ⇒ Finite -/
@[pibase topology T000303]
theorem finite_of_anticompactSpace_of_compactSpace (X : Type*) [TopologicalSpace X]
    [AnticompactSpace X] [CompactSpace X] :
    Finite X := by
  exact Set.finite_univ_iff.1 (AnticompactSpace.finite_of_isCompact _ isCompact_univ)


end PiBase
