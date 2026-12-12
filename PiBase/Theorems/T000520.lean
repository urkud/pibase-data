module

public import Mathlib
public import PiBase.Properties.HasGDeltaDiagonal
public import PiBase.Properties.SubmetrizableSpace

/-!
# T000520: Submetrizable ⇒ Has a $G_\delta$-diagonal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

lemma isGδ_preimage_diagonal_aux {X Y : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [TopologicalSpace Y] {f : Y → X} (hf : Continuous f) :
    IsGδ (Prod.map f f ⁻¹' diagonal X) :=
  isClosed_diagonal.isGδ.preimage (hf.prodMap hf)

/-- Submetrizable ⇒ Has a $G_\delta$-diagonal -/
@[pibase topology T000520]
theorem hasGDeltaDiagonal_of_submetrizableSpace (X : Type*) [TopologicalSpace X]
    [SubmetrizableSpace X] :
    HasGDeltaDiagonal X := by
  rename_i t _
  obtain ⟨t', ht, hm⟩ := SubmetrizableSpace.exists_coarser (X := X)
  exact @HasGDeltaDiagonal.mk X t
    (@isGδ_preimage_diagonal_aux X X t' hm t id (@continuous_id_of_le X t t' ht))

end PiBase
