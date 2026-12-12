module

public import Mathlib
public import PiBase.Properties.HasCountableExtent
public import PiBase.Properties.WeaklyCountablyCompactSpace

/-!
# T000569: Weakly countably compact ⇒ Has countable extent
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Weakly countably compact ⇒ Has countable extent -/
@[pibase topology T000569]
theorem hasCountableExtent_of_weaklyCountablyCompactSpace (X : Type*) [TopologicalSpace X]
    [WeaklyCountablyCompactSpace X] :
    HasCountableExtent X := by
  refine ⟨fun D hD hDd => ?_⟩
  by_contra hinf
  obtain ⟨x, hx⟩ := WeaklyCountablyCompactSpace.exists_accPt D (fun h => hinf h.countable)
  have hxD : x ∈ D := hD.closure_subset_iff.2 subset_rfl (accPt_iff_nhds.1 hx |> fun h =>
    mem_closure_iff_nhds.2 fun U hU => by
      obtain ⟨y, hy, -⟩ := h U hU
      exact ⟨y, hy⟩)
  have hopen : IsOpen ({⟨x, hxD⟩} : Set D) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hU, hUe⟩ := hopen
  have hxU : x ∈ U := by
    have : (⟨x, hxD⟩ : D) ∈ Subtype.val ⁻¹' U := by rw [hUe]; rfl
    exact this
  obtain ⟨y, ⟨hyU, hyD⟩, hyx⟩ := accPt_iff_nhds.1 hx U (hU.mem_nhds hxU)
  have : (⟨y, hyD⟩ : D) ∈ Subtype.val ⁻¹' U := hyU
  rw [hUe] at this
  exact hyx (congrArg Subtype.val this)

end PiBase
