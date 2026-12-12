module

public import Mathlib
public import PiBase.Properties.HasGDeltaPoints
public import PiBase.Properties.LocallyCountableSpace

/-!
# T000790: Locally countable ∧ $T_1$ ⇒ Has points $G_\delta$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally countable ∧ $T_1$ ⇒ Has points $G_\delta$

Proof adapted from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T790/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000790]
theorem hasGDeltaPoints_of_locallyCountableSpace_of_t1Space (X : Type*) [TopologicalSpace X]
    [LocallyCountableSpace X] [T1Space X] :
    HasGDeltaPoints X := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, ⟨hUo, hUc⟩, hxU, -⟩ :=
    LocallyCountableSpace.isTopologicalBasis.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have : {x} = U ∩ ⋂ y ∈ U \ {x}, {y}ᶜ := by
    ext z
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_sdiff]
    constructor
    · rintro rfl
      exact ⟨hxU, fun y hy hyz => hy.2 hyz.symm⟩
    · rintro ⟨hz, h⟩
      by_contra hne
      exact h z ⟨hz, hne⟩ rfl
  rw [this]
  refine hUo.isGδ.inter ?_
  exact IsGδ.biInter (hUc.mono Set.sdiff_subset) fun y _ => isOpen_compl_singleton.isGδ

end PiBase
