module

public import Mathlib
public import PiBase.Properties.HasPartitionTopology
public import PiBase.Properties.UltraparacompactSpace

/-!
# T000469: Partition topology ⇒ Ultraparacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Partition topology ⇒ Ultraparacompact -/
@[pibase topology T000469]
theorem ultraparacompactSpace_of_hasPartitionTopology (X : Type*) [TopologicalSpace X]
    [HasPartitionTopology X] :
    UltraparacompactSpace X := by
  have hopen : ∀ s : Set X, IsClosed s → IsOpen s := fun s hs ↦ by
    simpa using (HasPartitionTopology.isClosed_of_isOpen _ hs.isOpen_compl).isOpen_compl
  have hsymm : ∀ x z : X, z ∈ closure {x} → x ∈ closure {z} := fun x z hz ↦ by
    obtain ⟨_, h, rfl⟩ := mem_closure_iff.1 hz _ (hopen _ isClosed_closure)
      (subset_closure (mem_singleton z))
    exact h
  have heq : ∀ x z : X, z ∈ closure {x} → closure {z} = closure {x} := fun x z hz ↦
    Subset.antisymm (isClosed_closure.closure_subset_iff.2 (singleton_subset_iff.2 hz))
      (isClosed_closure.closure_subset_iff.2 (singleton_subset_iff.2 (hsymm x z hz)))
  refine ⟨fun 𝒰 h𝒰 ↦ ⟨range fun x ↦ closure {x}, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact hopen _ isClosed_closure
  · exact eq_univ_of_forall fun x ↦ ⟨_, ⟨x, rfl⟩, subset_closure rfl⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.1 (h𝒰.2.symm ▸ mem_univ x)
    exact ⟨U, hU, (HasPartitionTopology.isClosed_of_isOpen U (h𝒰.1 U hU)).closure_subset_iff.2
      (singleton_subset_iff.2 hxU)⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    refine Set.disjoint_left.2 fun z hzx hzy ↦ hne ?_
    exact (heq x z hzx).symm.trans (heq y z hzy)

end PiBase
