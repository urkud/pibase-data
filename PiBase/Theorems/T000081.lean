module

public import Mathlib
public import PiBase.Properties.KCSpace
public import PiBase.Properties.LocallyRelativelyCompactSpace

/-!
# T000081: Weakly locally compact ∧ KC ⇒ Locally relatively compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Weakly locally compact ∧ KC ⇒ Locally relatively compact

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T81/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000081]
theorem locallyRelativelyCompactSpace_of_weaklyLocallyCompactSpace_of_kcSpace (X : Type*)
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [KCSpace X] :
    LocallyRelativelyCompactSpace X := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  refine Filter.HasBasis.to_hasBasis' (Filter.basis_sets (𝓝 x)) ?_ fun s hs ↦ hs.1
  intro U hU
  refine ⟨interior K ∩ U, ⟨Filter.inter_mem (interior_mem_nhds.2 hxK) hU, ?_⟩, inter_subset_right⟩
  have hKc := KCSpace.isClosed_of_isCompact K hK
  exact hK.of_isClosed_subset isClosed_closure
    (closure_minimal (inter_subset_left.trans interior_subset) hKc)

end PiBase
