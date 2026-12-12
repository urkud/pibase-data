module

public import Mathlib
public import PiBase.Properties.HasPointWithUniqueNeighborhood
public import PiBase.Properties.UltraparacompactSpace

/-!
# T000556: Ultraparacompact ∧ Connected ∧ ¬Empty ⇒ Has a point with a unique neighborhood
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultraparacompact ∧ Connected ∧ ¬Empty ⇒ Has a point with a unique neighborhood -/
@[pibase topology T000556]
theorem hasPointWithUniqueNeighborhood_of_ultraparacompactSpace_of_preconnectedSpace_of_not_isEmpty
    (X : Type*) [TopologicalSpace X] [UltraparacompactSpace X] [PreconnectedSpace X]
    (h : ¬IsEmpty X) :
    HasPointWithUniqueNeighborhood X := by
  refine ⟨?_⟩
  by_contra hno
  have h1 : ∀ p : X, ∃ U, IsOpen U ∧ p ∈ U ∧ U ≠ univ := fun p => by
    by_contra h
    push Not at h
    refine hno ⟨p, le_antisymm le_top fun s hs => ?_⟩
    obtain ⟨U, hUs, hUo, hpU⟩ := mem_nhds_iff.1 hs
    have := h U hUo hpU
    rw [this] at hUs
    rw [Filter.mem_top]; exact eq_univ_of_univ_subset hUs
  choose U hUo hpU hUne using h1
  obtain ⟨𝒱, ⟨hVo, hVc⟩, hVr, hVd⟩ := UltraparacompactSpace.exists_refinement
    (X := X) (range U) ⟨by rintro _ ⟨p, rfl⟩; exact hUo p,
      eq_univ_of_forall fun p => mem_sUnion.2 ⟨U p, ⟨p, rfl⟩, hpU p⟩⟩
  obtain ⟨x0⟩ := not_isEmpty_iff.1 h
  obtain ⟨V, hV, hx0⟩ := mem_sUnion.1 (hVc.symm ▸ mem_univ x0)
  have hcl : IsOpen Vᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨W, hW, hyW⟩ := mem_sUnion.1 (hVc.symm ▸ mem_univ y)
    have hWV : W ≠ V := fun e => hy (e ▸ hyW)
    exact ⟨W, (hVd hW hV hWV).subset_compl_right, hVo W hW, hyW⟩
  have hclopen : IsClopen V := ⟨isOpen_compl_iff.1 hcl, hVo V hV⟩
  have hVu : V = univ := hclopen.eq_univ ⟨x0, hx0⟩
  obtain ⟨W, ⟨p, rfl⟩, hVW⟩ := hVr V hV
  exact hUne p (eq_univ_of_univ_subset (hVu ▸ hVW))

end PiBase
