module

public import Mathlib
public import PiBase.Properties.HereditarilyParacompactSpace

/-!
# T000744: Hereditarily paracompact ⇒ Paracompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily paracompact ⇒ Paracompact

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T744/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000744]
theorem paracompactSpace_of_hereditarilyParacompactSpace (X : Type*) [TopologicalSpace X]
    [HereditarilyParacompactSpace X] :
    ParacompactSpace X := by
  have := HereditarilyParacompactSpace.paracompact (X := X) Set.univ
  exact (Homeomorph.Set.univ X).symm.isClosedEmbedding.paracompactSpace

end PiBase
