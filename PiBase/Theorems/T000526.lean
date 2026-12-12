module

public import Mathlib
public import PiBase.Lemmas.Arc
public import PiBase.Properties.LocallyArcConnectedSpace
public import PiBase.Properties.LocallyHausdorffSpace

/-!
# T000526: Locally path connected ∧ Locally Hausdorff ⇒ Locally arc connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally path connected ∧ Locally Hausdorff ⇒ Locally arc connected -/
@[pibase topology T000526]
theorem locallyArcConnectedSpace_of_locallyPathConnectedSpace_of_locallyHausdorffSpace (X : Type*)
    [TopologicalSpace X] [LocallyPathConnectedSpace X] [LocallyHausdorffSpace X] :
    LocallyArcConnectedSpace X := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun a u hau hu ↦ ?_⟩
  obtain ⟨W, hW, hWt⟩ := LocallyHausdorffSpace.exists_nhds a
  set O := interior W ∩ u
  have hO : IsOpen O := isOpen_interior.inter hu
  have haO : a ∈ O := ⟨mem_interior_iff_mem_nhds.2 hW, hau⟩
  set V := pathComponentIn O a
  have hVO : V ⊆ O := pathComponentIn_subset
  have : T2Space V :=
    (Topology.IsEmbedding.inclusion (hVO.trans (inter_subset_left.trans interior_subset))).t2Space
  have : PathConnectedSpace V :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_pathComponentIn haO)
  refine ⟨V, ⟨hO.pathComponentIn a, ⟨fun x y hxy ↦ ?_⟩⟩, mem_pathComponentIn_self haO,
    hVO.trans inter_subset_right⟩
  obtain ⟨β, hβ, -⟩ := exists_arc_of_path (PathConnectedSpace.somePath x y) hxy
  exact ⟨β, hβ⟩

end PiBase
