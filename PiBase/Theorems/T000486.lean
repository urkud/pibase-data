module

public import Mathlib
public import PiBase.Properties.SigmaConnectedSpace
public import PiBase.Lemmas.Continuum

/-!
# T000486: Weakly locally compact ∧ Connected ∧ Locally connected ∧ $T_2$ ⇒ $\sigma$-connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Weakly locally compact ∧ Connected ∧ Locally connected ∧ $T_2$ ⇒ $\sigma$-connected -/
@[pibase topology T000486]
theorem sigmaConnectedSpace_of_weaklyLocallyCompactSpace_of_preconnectedSpace_of_locallyConnectedSpace_of_t2Space
    (X : Type*) [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [PreconnectedSpace X]
    [LocallyConnectedSpace X] [T2Space X] :
    SigmaConnectedSpace X := by
  have hU : ∀ x : X, ∃ U, IsOpen U ∧ x ∈ U ∧ IsCompact (closure U) ∧ IsConnected (closure U) := by
    intro x
    obtain ⟨C, hC, hCx⟩ := exists_compact_mem_nhds x
    obtain ⟨U, ⟨hUo, hxU, hUc⟩, hUC⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.1 hCx
    exact ⟨U, hUo, hxU, hC.of_isClosed_subset isClosed_closure
      (hC.isClosed.closure_subset_iff.2 hUC), hUc.closure⟩
  choose U hUo hxU hUc hUconn using hU
  let S : X → Set X := fun x ↦ {y | ∃ K, IsCompact K ∧ IsConnected K ∧ x ∈ K ∧ y ∈ K}
  have hext : ∀ x y z w, z ∈ S x → z ∈ closure (U y) → w ∈ closure (U y) → w ∈ S x := by
    rintro x y z w ⟨K, hK, hKc, hxK, hzK⟩ hz hw
    exact ⟨K ∪ closure (U y), hK.union (hUc y), hKc.union ⟨z, hzK, hz⟩ (hUconn y), .inl hxK,
      .inr hw⟩
  have hS : ∀ x, S x = univ := by
    intro x
    refine IsClopen.eq_univ ⟨?_, ?_⟩ ⟨x, closure (U x), hUc x, hUconn x,
      subset_closure (hxU x), subset_closure (hxU x)⟩
    · refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun y hy ↦
        ⟨U y, fun z hz hzS ↦ hy ?_, hUo y, hxU y⟩)
      exact hext x y z y hzS (subset_closure hz) (subset_closure (hxU y))
    · exact isOpen_iff_forall_mem_open.2 fun y hy ↦ ⟨U y, fun z hz ↦
        hext x y y z hy (subset_closure (hxU y)) (subset_closure hz), hUo y, hxU y⟩
  refine ⟨fun F hF hd hcov i ⟨x, hx⟩ j ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨K, hK, hKc, hxK, hyK⟩ : y ∈ S x := hS x ▸ mem_univ y
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : PreconnectedSpace K := Subtype.preconnectedSpace hKc.isPreconnected
  have := subsingleton_of_compactSpace_of_preconnectedSpace (fun n ↦ ((↑) : K → X) ⁻¹' F n)
    (fun n ↦ (hF n).preimage continuous_subtypeVal)
    (fun i j hij ↦ (hd hij).preimage _)
    (by rw [← preimage_iUnion, hcov, preimage_univ])
  exact this ⟨⟨x, hxK⟩, hx⟩ ⟨⟨y, hyK⟩, hy⟩


end PiBase
