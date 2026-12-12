module

public import Mathlib
public import PiBase.Properties.HasGDeltaPoints

/-!
# T000540: $T_2$ ∧ Hereditarily Lindelöf ⇒ Has points $G_\delta$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_2$ ∧ Hereditarily Lindelöf ⇒ Has points $G_\delta$ -/
@[pibase topology T000540]
theorem hasGDeltaPoints_of_t2Space_of_hereditarilyLindelofSpace (X : Type*) [TopologicalSpace X]
    [T2Space X] [HereditarilyLindelofSpace X] :
    HasGDeltaPoints X := by
  refine ⟨fun x ↦ ?_⟩
  have hsep : ∀ y ∈ ({x}ᶜ : Set X), ∃ u, IsOpen u ∧ y ∈ u ∧ x ∉ closure u := fun y hy ↦ by
    obtain ⟨u, v, hu, hv, hyu, hxv, huv⟩ := t2_separation (show y ≠ x from hy)
    exact ⟨u, hu, hyu, fun h ↦ (huv.closure_left hv).notMem_of_mem_left h hxv⟩
  choose u hu hyu hxu using hsep
  obtain ⟨t, htc, hts⟩ := (HereditarilyLindelofSpace.isLindelof ({x}ᶜ : Set X)).elim_nhds_subcover'
    u fun y hy ↦ (hu y hy).mem_nhds (hyu y hy)
  have : {x} = ⋂ y ∈ t, (closure (u y y.2))ᶜ := by
    ext z
    simp only [mem_singleton_iff, mem_iInter, mem_compl_iff]
    constructor
    · rintro rfl y _
      exact hxu y y.2
    · intro hz
      by_contra hzx
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hts hzx)
      exact hz y hy (subset_closure hzy)
  rw [this]
  exact IsGδ.biInter htc fun y _ ↦ isClosed_closure.isOpen_compl.isGδ

end PiBase
