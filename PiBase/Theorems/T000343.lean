module

public import Mathlib
public import PiBase.Properties.StronglyParacompactSpace

/-!
# T000343: Strongly paracompact ⇒ Paracompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Strongly paracompact ⇒ Paracompact -/
@[pibase topology T000343]
theorem paracompactSpace_of_stronglyParacompactSpace (X : Type*) [TopologicalSpace X]
    [StronglyParacompactSpace X] :
    ParacompactSpace X := by
  refine ⟨fun α s hso hsU ↦ ?_⟩
  obtain ⟨𝒱, h𝒱, hr, hsf⟩ := StronglyParacompactSpace.exists_refinement (range s)
    ⟨forall_mem_range.2 hso, by rwa [sUnion_range]⟩
  refine ⟨𝒱, (↑), fun V ↦ h𝒱.1 V V.2, by rw [← sUnion_eq_iUnion, h𝒱.2], fun x ↦ ?_, ?_⟩
  · obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 (h𝒱.2.symm ▸ mem_univ x : x ∈ ⋃₀ 𝒱)
    refine ⟨V, (h𝒱.1 V hV).mem_nhds hxV, ?_⟩
    have := (hsf V hV).preimage (f := ((↑) : 𝒱 → Set X)) Subtype.val_injective.injOn
    refine this.subset fun W hW ↦ ⟨W.2, ?_⟩
    simpa [inter_comm] using hW
  · rintro ⟨V, hV⟩
    obtain ⟨_, ⟨a, rfl⟩, h⟩ := hr V hV
    exact ⟨a, h⟩

end PiBase
