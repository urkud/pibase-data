module

public import Mathlib
public import PiBase.Properties.DoorSpace
public import PiBase.Properties.ScatteredSpace

/-!
# T000145: Door ∧ $T_2$ ⇒ Scattered
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Door ∧ $T_2$ ⇒ Scattered -/
@[pibase topology T000145]
theorem scatteredSpace_of_doorSpace_of_t2Space (X : Type*) [TopologicalSpace X] [DoorSpace X]
    [T2Space X] :
    ScatteredSpace X := by
  have key : ∀ x y : X, ¬IsOpen {x} → ¬IsOpen {y} → x = y := by
    intro x y hx hy
    by_contra hne
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
    rcases DoorSpace.isOpen_or_isClosed (insert y (U \ {x})) with h | h
    · refine hy ?_
      convert h.inter hV using 1
      ext z
      simp only [mem_singleton_iff, mem_inter_iff, mem_insert_iff, Set.mem_sdiff]
      constructor
      · rintro rfl; exact ⟨.inl rfl, hyV⟩
      · rintro ⟨rfl | ⟨hzU, -⟩, hzV⟩
        · rfl
        · exact absurd rfl (hUV.ne_of_mem hzU hzV)
    · refine hx ?_
      convert h.isOpen_compl.inter hU using 1
      ext z
      simp only [mem_singleton_iff, mem_inter_iff, mem_compl_iff, mem_insert_iff, Set.mem_sdiff]
      constructor
      · rintro rfl
        refine ⟨?_, hxU⟩
        rintro (rfl | ⟨-, h⟩)
        exacts [hne rfl, h rfl]
      · rintro ⟨hz, hzU⟩
        by_contra hzx
        exact hz (.inr ⟨hzU, hzx⟩)
  refine ⟨fun S ⟨x, hx⟩ ↦ ?_⟩
  by_cases h : ∃ y ∈ S, IsOpen ({y} : Set X)
  · obtain ⟨y, hy, hyo⟩ := h
    exact ⟨y, hy, {y}, hyo, by simpa using hy⟩
  · push Not at h
    refine ⟨x, hx, univ, isOpen_univ, ?_⟩
    rw [univ_inter]
    exact eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy ↦ key y x (h y hy) (h x hx)⟩


end PiBase
