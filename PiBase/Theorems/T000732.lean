module

public import Mathlib
public import PiBase.Properties.SubparacompactSpace
public import PiBase.Properties.UltraconnectedSpace

/-!
# T000732: Alexandrov ∧ Connected ∧ Subparacompact ⇒ Ultraconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Alexandrov ∧ Connected ∧ Subparacompact ⇒ Ultraconnected -/
@[pibase topology T000732]
theorem ultraconnectedSpace_of_alexandrovDiscrete_of_preconnectedSpace_of_subparacompactSpace
    (X : Type*) [TopologicalSpace X] [AlexandrovDiscrete X] [PreconnectedSpace X]
    [SubparacompactSpace X] :
    UltraconnectedSpace X := by
  have key : ∀ x : X, ∃ a, x ⤳ a ∧ ∀ w, x ⤳ w → w ⤳ a := by
    intro x
    have hcov : IsOpenSetCover {U : Set X | ∃ c, U = {z | z ⤳ c}} := by
      refine ⟨?_, eq_univ_of_forall fun z => ⟨{z' | z' ⤳ z}, ⟨z, rfl⟩, specializes_rfl⟩⟩
      rintro _ ⟨c, rfl⟩
      rw [isOpen_iff_forall_specializes]
      intro z w hzw hw
      exact hzw.trans hw
    obtain ⟨𝒱, h1, h2, h3, -⟩ := SubparacompactSpace.exists_refinement _ hcov
    have : x ∈ ⋃₀ 𝒱 := by rw [h1]; trivial
    obtain ⟨V, hV, hxV⟩ := this
    obtain ⟨_, ⟨c, rfl⟩, hVc⟩ := h3 V hV
    refine ⟨c, hVc hxV, fun w hw => hVc ?_⟩
    exact hw.mem_closed (h2 V hV) hxV
  refine ⟨fun A B hA hB ⟨x, hxA⟩ ⟨y, hyB⟩ => ?_⟩
  obtain ⟨a, hxa, hxw⟩ := key x
  have hC : IsClopen {z : X | z ⤳ a} := by
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, isOpen_iff_forall_specializes]
      intro z w hzw hw hz
      apply hw
      obtain ⟨c, hzc, hzw'⟩ := key z
      have h1 : a ⤳ c := hzw' a hz
      have h2 : c ⤳ a := hxw c (hxa.trans h1)
      exact (hzw' w hzw).trans h2
    · rw [isOpen_iff_forall_specializes]
      intro z w hzw hw
      exact hzw.trans hw
  have hCu : {z : X | z ⤳ a} = univ := by
    rcases isClopen_iff.1 hC with h | h
    · have : a ∈ {z : X | z ⤳ a} := specializes_rfl
      rw [h] at this
      exact absurd this (notMem_empty _)
    · exact h
  have hya : y ⤳ a := by
    have : y ∈ {z : X | z ⤳ a} := by rw [hCu]; trivial
    exact this
  exact ⟨a, hxa.mem_closed hA hxA, hya.mem_closed hB hyB⟩

end PiBase
