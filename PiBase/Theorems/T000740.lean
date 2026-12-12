module

public import Mathlib
public import PiBase.Properties.HereditarilyRealcompactSpace
public import PiBase.Properties.RealcompactSpace

/-!
# T000740: Hereditarily realcompact ⇒ Realcompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily realcompact ⇒ Realcompact

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T740/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000740]
theorem realcompactSpace_of_hereditarilyRealcompactSpace (X : Type*) [TopologicalSpace X]
    [HereditarilyRealcompactSpace X] :
    RealcompactSpace X := by
  obtain ⟨Γ, f, hf⟩ :=
    (HereditarilyRealcompactSpace.realcompact (Set.univ : Set X)).exists_closedEmbedding
  exact ⟨⟨Γ, f ∘ (Homeomorph.Set.univ X).symm, hf.comp (Homeomorph.isClosedEmbedding _)⟩⟩

end PiBase
