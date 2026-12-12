module

public import Mathlib
public import PiBase.Properties.KCSpace

/-!
# T000497: Locally compact ∧ KC ⇒ $T_{3 \frac{1}{2}}$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally compact ∧ KC ⇒ $T_{3 \frac{1}{2}}$ -/
@[pibase topology T000497]
theorem t35Space_of_locallyCompactSpace_of_kcSpace (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] [KCSpace X] :
    T35Space X := by
  have : T1Space X := ⟨fun x ↦ KCSpace.isClosed_of_isCompact _ isCompact_singleton⟩
  have : RegularSpace X := by
    refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs ↦ ?_
    obtain ⟨t, ht, hts, htc⟩ := local_compact_nhds hs
    exact ⟨t, ht, KCSpace.isClosed_of_isCompact _ htc, hts⟩
  have : CompletelyRegularSpace X :=
    OnePoint.isOpenEmbedding_coe.isInducing.completelyRegularSpace
  exact {}

end PiBase
