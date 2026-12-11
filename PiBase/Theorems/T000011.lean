module

public import Mathlib
public import PiBase.Properties.HasCountableKNetwork
public import PiBase.Properties.HasCountableNetwork

/-!
# T000011: Has a countable $k$-network ⇒ Has a countable network
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a countable $k$-network ⇒ Has a countable network -/
@[pibase topology T000011]
theorem hasCountableNetwork_of_hasCountableKNetwork (X : Type*) [TopologicalSpace X]
    [HasCountableKNetwork X] :
    HasCountableNetwork X := by
  obtain ⟨𝒩, hk, hc⟩ := HasCountableKNetwork.exists_kNetwork (X := X)
  refine ⟨⟨𝒩, fun U hU x hx ↦ ?_, hc⟩⟩
  obtain ⟨𝒩', h𝒩', -, hx', hU'⟩ := hk {x} U isCompact_singleton hU (by simpa)
  obtain ⟨A, hA, hxA⟩ := hx' rfl
  exact ⟨A, h𝒩' hA, hxA, (subset_sUnion_of_mem hA).trans hU'⟩

end PiBase
