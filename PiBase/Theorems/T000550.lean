module

public import Mathlib
public import PiBase.Properties.ShrinkingSpace
public import PiBase.Properties.UltraparacompactSpace

/-!
# T000550: Shrinking ∧ Hyperconnected ⇒ Ultraparacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Shrinking ∧ Hyperconnected ⇒ Ultraparacompact -/
@[pibase topology T000550]
theorem ultraparacompactSpace_of_shrinkingSpace_of_preirreducibleSpace (X : Type*)
    [TopologicalSpace X] [ShrinkingSpace X] [PreirreducibleSpace X] :
    UltraparacompactSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  cases isEmpty_or_nonempty X with
  | inl _ => exact ⟨𝒰, h𝒰, fun U hU ↦ ⟨U, hU, subset_rfl⟩, fun U _ V _ _ ↦
      disjoint_left.2 fun x ↦ isEmptyElim x⟩
  | inr _ =>
  have : IrreducibleSpace X := ⟨‹_›⟩
  obtain ⟨V, hV, hVcov⟩ := ShrinkingSpace.exists_shrinking 𝒰 (fun U ↦ (U : Set X))
    (fun U ↦ h𝒰.1 _ U.2) (by rw [← sUnion_eq_iUnion]; exact h𝒰.2)
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U, hU⟩ := mem_iUnion.1 (hVcov ▸ mem_univ x)
  have hd : closure (V U) = univ := ((hV U).1.dense ⟨x, hU⟩).closure_eq
  refine ⟨{univ}, ⟨by simp, by simp⟩, ?_, by simp⟩
  rintro _ rfl
  exact ⟨U, U.2, hd ▸ (hV U).2⟩

end PiBase
