module

public import Mathlib
public import PiBase.Properties.SubmetrizableSpace

/-!
# T000534: Countably compact ∧ Submetrizable ⇒ Metrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A continuous injection of a countably compact space into a metrizable space is an
embedding, so its domain is metrizable. -/
lemma metrizableSpace_of_continuous_injective_aux {X Y : Type*} [TopologicalSpace X]
    [CountablyCompactSpace X] [TopologicalSpace Y] [MetrizableSpace Y] {f : X → Y}
    (hf : Continuous f) (hinj : Function.Injective f) : MetrizableSpace X := by
  refine (IsClosedEmbedding.of_continuous_injective_isClosedMap hf hinj fun F hF ↦ ?_)
    |>.isEmbedding.metrizableSpace
  exact ((hF.isCountablyCompact.image hf).isSeqCompact).isCompact.isClosed

/-- Countably compact ∧ Submetrizable ⇒ Metrizable -/
@[pibase topology T000534]
theorem metrizableSpace_of_countablyCompactSpace_of_submetrizableSpace (X : Type*)
    [TopologicalSpace X] [CountablyCompactSpace X] [SubmetrizableSpace X] :
    TopologicalSpace.MetrizableSpace X := by
  rename_i t _ _
  obtain ⟨t', ht, hm⟩ := SubmetrizableSpace.exists_coarser (X := X)
  exact @metrizableSpace_of_continuous_injective_aux X X t _ t' hm id
    (@continuous_id_of_le X t t' ht) Function.injective_id

end PiBase
