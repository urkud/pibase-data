module

public import Mathlib
public import PiBase.Properties.AnticompactSpace
public import PiBase.Properties.HasSigmaLocallyFiniteKNetwork
public import PiBase.Properties.HasSigmaLocallyFiniteNetwork

/-!
# T000678: Anticompact ∧ Has a $\sigma$-locally finite network ⇒ Has a $\sigma$-locally finite
  $k$-network
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Anticompact ∧ Has a $\sigma$-locally finite network ⇒ Has a $\sigma$-locally finite $k$-network
-/
@[pibase topology T000678]
theorem hasSigmaLocallyFiniteKNetwork_of_anticompactSpace_of_hasSigmaLocallyFiniteNetwork
    (X : Type*) [TopologicalSpace X] [AnticompactSpace X] [HasSigmaLocallyFiniteNetwork X] :
    HasSigmaLocallyFiniteKNetwork X := by
  obtain ⟨𝒩, h𝒩, hσ⟩ := HasSigmaLocallyFiniteNetwork.exists_network (X := X)
  refine ⟨⟨𝒩, ?_, hσ⟩⟩
  intro K U hK hU hKU
  have hfin : K.Finite := AnticompactSpace.finite_of_isCompact K hK
  have : ∀ x : K, ∃ A ∈ 𝒩, (x : X) ∈ A ∧ A ⊆ U := fun x ↦ h𝒩 U hU x (hKU x.2)
  choose A hA hxA hAU using this
  have := hfin.to_subtype
  refine ⟨range A, ?_, finite_range A, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact hA x
  · intro x hx
    exact mem_sUnion.2 ⟨A ⟨x, hx⟩, ⟨_, rfl⟩, hxA ⟨x, hx⟩⟩
  · rintro x hx
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := mem_sUnion.1 hx
    exact hAU y hy

end PiBase
