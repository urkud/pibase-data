module

public import Mathlib
public import PiBase.Properties.HasCountableKNetwork

/-!
# T000687: Noetherian ∧ Has a countable $k$-network ⇒ Second countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Noetherian ∧ Has a countable $k$-network ⇒ Second countable -/
@[pibase topology T000687]
theorem secondCountableTopology_of_noetherianSpace_of_hasCountableKNetwork (X : Type*)
    [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] [HasCountableKNetwork X] :
    SecondCountableTopology X := by
  obtain ⟨𝒩, hk, hc⟩ := HasCountableKNetwork.exists_kNetwork (X := X)
  have hcnt : {U : Set X | IsOpen U}.Countable := by
    refine ((Set.countable_ofPred_finite_subset hc).image (fun t ↦ ⋃₀ t)).mono fun U hU ↦ ?_
    obtain ⟨𝒩', h1, h2, h3, h4⟩ := hk U U (NoetherianSpace.isCompact U) hU subset_rfl
    exact ⟨𝒩', ⟨h2, h1⟩, subset_antisymm h4 h3⟩
  exact isTopologicalBasis_opens.secondCountableTopology hcnt

end PiBase
