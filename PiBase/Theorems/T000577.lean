module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.DoorSpace

/-!
# T000577: Door ∧ $T_2$ ∧ ¬Discrete ⇒ Almost discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Door ∧ $T_2$ ∧ ¬Discrete ⇒ Almost discrete -/
@[pibase topology T000577]
theorem almostDiscreteSpace_of_doorSpace_of_t2Space_of_not_discreteTopology (X : Type*)
    [TopologicalSpace X] [DoorSpace X] [T2Space X] (h : ¬DiscreteTopology X) :
    AlmostDiscreteSpace X := by
  have hne : ∃ p : X, ¬IsOpen {p} := by
    by_contra hall
    push Not at hall
    exact h (discreteTopology_iff_isOpen_singleton.2 hall)
  obtain ⟨p, hp⟩ := hne
  refine ⟨⟨p, hp, fun x hx ↦ ?_⟩⟩
  by_contra hxo
  obtain ⟨U, V, hU, hV, hpU, hxV, hUV⟩ := t2_separation (Ne.symm hx)
  -- hpU : p ∈ U, hxV : x ∈ V (after separation)
  set S : Set X := {p} ∪ (V \ {x}) with hS
  have hSo : ¬IsOpen S := by
    intro hSo
    apply hp
    have : {p} = S ∩ U := by
      ext z
      simp only [hS, mem_inter_iff, mem_union, mem_singleton_iff, Set.mem_sdiff]
      constructor
      · rintro rfl; exact ⟨Or.inl rfl, hpU⟩
      · rintro ⟨h1 | ⟨h1, -⟩, h2⟩
        · exact h1
        · exact absurd h1 (disjoint_left.1 hUV h2)
    rw [this]; exact hSo.inter hU
  have hSc : ¬IsClosed S := by
    intro hSc
    have hxcl : x ∈ closure (V \ {x}) := by
      rw [mem_closure_iff]
      intro W hW hxW
      by_contra hempty
      apply hxo
      have : {x} = W ∩ V := by
        ext z
        simp only [mem_inter_iff, mem_singleton_iff]
        constructor
        · rintro rfl; exact ⟨hxW, hxV⟩
        · rintro ⟨h1, h2⟩
          by_contra hzx
          exact hempty ⟨z, h1, h2, hzx⟩
      rw [this]; exact hW.inter hV
    have := hSc.closure_subset_iff.2 subset_union_right hxcl
    simp only [hS, mem_union, mem_singleton_iff, Set.mem_sdiff] at this
    rcases this with h1 | ⟨-, h1⟩
    · exact hx h1
    · simp at h1
  exact (DoorSpace.isOpen_or_isClosed S).elim hSo hSc

end PiBase
