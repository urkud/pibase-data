module

public import Mathlib
public import PiBase.Properties.HasPartitionTopology

/-!
# T000252: Partition topology ⇒ Pseudometrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Partition topology ⇒ Pseudometrizable -/
@[pibase topology T000252]
theorem pseudoMetrizableSpace_of_hasPartitionTopology (X : Type*) [TopologicalSpace X]
    [HasPartitionTopology X] :
    TopologicalSpace.PseudoMetrizableSpace X := by
  have hopen : ∀ s : Set X, IsClosed s → IsOpen s := fun s hs ↦ by
    simpa using (HasPartitionTopology.isClosed_of_isOpen _ hs.isOpen_compl).isOpen_compl
  have : R0Space X := ⟨⟨fun x y h ↦ by
    rw [specializes_iff_forall_open] at h ⊢
    intro U hU hxU
    by_contra hyU
    exact (h _ (HasPartitionTopology.isClosed_of_isOpen U hU).isOpen_compl hyU) hxU⟩⟩
  have : DiscreteTopology (SeparationQuotient X) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun q ↦ ?_
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    rw [← SeparationQuotient.isQuotientMap_mk.isOpen_preimage]
    convert hopen _ (isClosed_closure (s := {x})) using 1
    ext y
    simp [SeparationQuotient.mk_eq_mk, ← specializes_iff_mem_closure,
      specializes_iff_inseparable]
    exact ⟨Inseparable.symm, Inseparable.symm⟩
  exact SeparationQuotient.isInducing_mk.pseudoMetrizableSpace

end PiBase
