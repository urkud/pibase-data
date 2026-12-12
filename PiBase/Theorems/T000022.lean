module

public import Mathlib
public import PiBase.Properties.AnticompactSpace
public import PiBase.Properties.HasCountableKNetwork

/-!
# T000022: Anticompact ∧ Countable ⇒ Has a countable $k$-network
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Anticompact ∧ Countable ⇒ Has a countable $k$-network

Proof adapted from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T22/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000022]
theorem hasCountableKNetwork_of_anticompactSpace_of_countable (X : Type*) [TopologicalSpace X]
    [AnticompactSpace X] [Countable X] :
    HasCountableKNetwork X := by
  refine ⟨{F | F.Finite}, fun K U hK hU hKU ↦ ?_, ?_⟩
  · have hf := AnticompactSpace.finite_of_isCompact K hK
    exact ⟨{K}, by simpa using hf, by simp, by simp, by simpa using hKU⟩
  · exact (Set.countable_ofPred_finite_subset (Set.countable_univ)).mono (by simp)

end PiBase
