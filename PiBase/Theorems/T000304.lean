module

public import Mathlib
public import PiBase.Properties.AnticompactSpace

/-!
# T000304: Anticompact ∧ $\sigma$-compact ⇒ Countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Anticompact ∧ $\sigma$-compact ⇒ Countable -/
@[pibase topology T000304]
theorem countable_of_anticompactSpace_of_sigmaCompactSpace (X : Type*) [TopologicalSpace X]
    [AnticompactSpace X] [SigmaCompactSpace X] :
    Countable X := by
  rw [← Set.countable_univ_iff, ← iUnion_compactCovering]
  exact countable_iUnion fun n ↦
    (AnticompactSpace.finite_of_isCompact _ (isCompact_compactCovering X n)).countable


end PiBase
