module

public import Mathlib

/-!
# Lemmas about cut points
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

variable {X : Type*} [TopologicalSpace X]

/-- If `X \ {p}` is not preconnected, then there are open sets `u`, `v` of `X` that cover
`X \ {p}`, meet it, and are disjoint on it. -/
theorem exists_open_split_of_not_isPreconnected_compl_singleton {p : X}
    (h : ¬IsPreconnected ({p}ᶜ : Set X)) :
    ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ (∀ x ≠ p, x ∈ u ∨ x ∈ v) ∧ (∃ x ≠ p, x ∈ u) ∧
      (∃ x ≠ p, x ∈ v) ∧ ∀ x ≠ p, x ∈ u → x ∉ v := by
  unfold IsPreconnected at h
  push Not at h
  obtain ⟨u, v, hu, hv, hs, ⟨a, ha, hau⟩, ⟨b, hb, hbv⟩, hd⟩ := h
  refine ⟨u, v, hu, hv, fun x hx => ?_, ⟨a, ha, hau⟩, ⟨b, hb, hbv⟩, fun x hx hxu hxv => ?_⟩
  · exact hs hx
  · have : x ∈ ({p}ᶜ ∩ (u ∩ v) : Set X) := ⟨hx, hxu, hxv⟩
    rw [hd] at this
    exact this
end PiBase
