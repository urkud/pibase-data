module

public import Mathlib
public import PiBase.Properties.LocallyPseudoMetrizableSpace

/-!
# T000521: Locally pseudometrizable ⇒ Quasi-sober
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally pseudometrizable ⇒ Quasi-sober -/
@[pibase topology T000521]
theorem quasiSober_of_locallyPseudoMetrizableSpace (X : Type*) [TopologicalSpace X]
    [LocallyPseudoMetrizableSpace X] :
    QuasiSober X := by
  have : ∀ s : {V : Set X | IsOpen V ∧ PseudoMetrizableSpace V}, QuasiSober s := fun s ↦
    have := s.2.2
    inferInstance
  refine quasiSober_of_open_cover {V : Set X | IsOpen V ∧ PseudoMetrizableSpace V}
    (fun s ↦ s.2.1) ?_
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨U, hU, hUm⟩ := LocallyPseudoMetrizableSpace.exists_nhds x
  exact ⟨interior U, ⟨isOpen_interior,
    (Topology.IsEmbedding.inclusion interior_subset).isInducing.pseudoMetrizableSpace⟩,
    mem_interior_iff_mem_nhds.2 hU⟩

end PiBase
