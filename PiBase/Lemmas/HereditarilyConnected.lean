module

public import Mathlib
public import PiBase.Properties.HereditarilyConnectedSpace

/-!
# Lemmas about hereditarily connected spaces

In a hereditarily connected space, the open sets (and hence the closed sets) are totally
ordered by inclusion.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

variable {X : Type*} [TopologicalSpace X] [HereditarilyConnectedSpace X]

/-- In a hereditarily connected space, any two open sets are comparable. -/
theorem HereditarilyConnectedSpace.isOpen_total {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    U ⊆ V ∨ V ⊆ U := by
  by_contra h
  simp only [not_or, not_subset] at h
  obtain ⟨⟨x, hxU, hxV⟩, ⟨y, hyV, hyU⟩⟩ := h
  obtain ⟨z, hz, hzU, hzV⟩ := HereditarilyConnectedSpace.isPreconnected ({x, y} : Set X) U V
    hU hV (by rintro _ (rfl | rfl) <;> simp [*]) ⟨x, by simp, hxU⟩ ⟨y, by simp, hyV⟩
  rcases hz with rfl | rfl
  exacts [hxV hzV, hyU hzU]

/-- In a hereditarily connected space, any two closed sets are comparable. -/
theorem HereditarilyConnectedSpace.isClosed_total {F G : Set X} (hF : IsClosed F)
    (hG : IsClosed G) : F ⊆ G ∨ G ⊆ F := by
  rcases HereditarilyConnectedSpace.isOpen_total hF.isOpen_compl hG.isOpen_compl with h | h
  · exact Or.inr (compl_subset_compl.1 h)
  · exact Or.inl (compl_subset_compl.1 h)

/-- In a hereditarily connected space, any two points are comparable for specialization. -/
theorem HereditarilyConnectedSpace.specializes_total (x y : X) : x ⤳ y ∨ y ⤳ x := by
  rcases HereditarilyConnectedSpace.isClosed_total (isClosed_closure (s := {x}))
    (isClosed_closure (s := {y})) with h | h
  · exact Or.inr (specializes_iff_mem_closure.2 (h (subset_closure rfl)))
  · exact Or.inl (specializes_iff_mem_closure.2 (h (subset_closure rfl)))

end PiBase
