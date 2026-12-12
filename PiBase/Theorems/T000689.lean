module

public import Mathlib
public import PiBase.Properties.HasPartitionTopology
public import PiBase.Properties.LocallyCountableSpace
public import PiBase.Properties.LocallyPseudoMetrizableSpace
public import PiBase.Lemmas.CountableConnected

/-!
# T000689: Locally countable ∧ Locally pseudometrizable ∧ Locally connected ⇒ Partition topology
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally countable ∧ Locally pseudometrizable ∧ Locally connected ⇒ Partition topology -/
@[pibase topology T000689]
theorem hasPartitionTopology_of_locallyCountableSpace_of_locallyPseudoMetrizableSpace_of_locallyConnectedSpace
    (X : Type*) [TopologicalSpace X] [LocallyCountableSpace X] [LocallyPseudoMetrizableSpace X]
    [LocallyConnectedSpace X] :
    HasPartitionTopology X := by
  refine ⟨fun W hW ↦ ?_⟩
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨U, hU, hUm⟩ := LocallyPseudoMetrizableSpace.exists_nhds x
  obtain ⟨C, ⟨hCo, hCc⟩, hxC, hCU⟩ :=
    (LocallyCountableSpace.isTopologicalBasis (X := X)).mem_nhds_iff.1 hU
  set D := connectedComponentIn C x with hDdef
  have hDo : IsOpen D := hCo.connectedComponentIn
  have hxD : x ∈ D := mem_connectedComponentIn hxC
  have hDC : D ⊆ C := connectedComponentIn_subset _ _
  have hDpc : IsPreconnected D := isPreconnected_connectedComponentIn
  have hDU : D ⊆ U := hDC.trans hCU
  have hins : ∀ y ∈ D, Inseparable x y := by
    intro y hy
    let : PseudoMetricSpace U := pseudoMetrizableSpacePseudoMetric U
    let D' : Set U := Subtype.val ⁻¹' D
    have hD'c : D'.Countable := (hCc.mono hDC).preimage Subtype.val_injective
    have himg : Subtype.val '' D' = D := by
      rw [Subtype.image_preimage_coe]; exact inter_eq_right.2 hDU |>.symm ▸ rfl
    have hD'pc : IsPreconnected D' := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]; exact hDpc
    have := dist_eq_zero_of_countable_isPreconnected hD'c hD'pc
      (a := ⟨x, hDU hxD⟩) (b := ⟨y, hDU hy⟩) hxD hy
    have hi : Inseparable (⟨x, hDU hxD⟩ : U) ⟨y, hDU hy⟩ := Metric.inseparable_iff.2 this
    exact hi.map continuous_subtypeVal
  obtain ⟨y, hyD, hyW⟩ := mem_closure_iff.1 hx D hDo hxD |>.imp fun y hy ↦ hy
  exact ((hins y hyD).mem_open_iff hW).2 hyW

end PiBase
