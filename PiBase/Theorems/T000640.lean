module

public import Mathlib
public import PiBase.Properties.ParaLindelofSpace
public import PiBase.Properties.WeaklyLindelofSpace

/-!
# T000640: Para-Lindelöf ∧ Weakly Lindelöf ⇒ Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Para-Lindelöf ∧ Weakly Lindelöf ⇒ Lindelöf -/
@[pibase topology T000640]
theorem lindelofSpace_of_paraLindelofSpace_of_weaklyLindelofSpace (X : Type*) [TopologicalSpace X]
    [ParaLindelofSpace X] [WeaklyLindelofSpace X] :
    LindelofSpace X := by
  refine isLindelof_univ_iff.1 (isLindelof_iff_countable_subcover.2 ?_)
  intro ι U hU hcov
  have h𝒰 : IsOpenSetCover (range U) :=
    ⟨by rintro _ ⟨i, rfl⟩; exact hU i, by simpa [sUnion_range, eq_univ_iff_forall] using hcov⟩
  obtain ⟨𝒱, h𝒱, href, hlc⟩ := ParaLindelofSpace.exists_refinement _ h𝒰
  choose N hN hNc using hlc
  set G : X → Set X := fun x ↦ interior (N x) with hG
  have hGo : ∀ x, IsOpen (G x) := fun x ↦ isOpen_interior
  have h𝒢 : IsOpenSetCover (range G) :=
    ⟨by rintro _ ⟨x, rfl⟩; exact hGo x,
      eq_univ_of_forall fun x ↦ ⟨G x, ⟨x, rfl⟩, mem_interior_iff_mem_nhds.2 (hN x)⟩⟩
  obtain ⟨𝒲, h𝒲, h𝒲c, h𝒲d⟩ := WeaklyLindelofSpace.exists_countable _ h𝒢
  have hS : ∀ W ∈ 𝒲, {V ∈ 𝒱 | (V ∩ W).Nonempty}.Countable := fun W hW ↦ by
    obtain ⟨x, rfl⟩ := h𝒲 hW
    refine Set.Countable.mono ?_ (hNc x)
    rintro V ⟨hV, y, hy1, hy2⟩
    exact ⟨hV, y, hy1, interior_subset hy2⟩
  have h𝒱₀ : {V ∈ 𝒱 | ∃ W ∈ 𝒲, (V ∩ W).Nonempty}.Countable := by
    refine Set.Countable.mono ?_ (h𝒲c.biUnion hS)
    rintro V ⟨hV, W, hW, hVW⟩
    exact mem_biUnion hW ⟨hV, hVW⟩
  have hcov𝒱 : ∀ y : X, ∃ V ∈ 𝒱, ∃ W ∈ 𝒲, y ∈ V ∧ (V ∩ W).Nonempty := fun y ↦ by
    obtain ⟨V, hV, hyV⟩ : y ∈ ⋃₀ 𝒱 := by rw [h𝒱.2]; trivial
    obtain ⟨z, hzV, hz⟩ := h𝒲d.inter_open_nonempty V (h𝒱.1 V hV) ⟨y, hyV⟩
    obtain ⟨W, hW, hzW⟩ := hz
    exact ⟨V, hV, W, hW, hyV, z, hzV, hzW⟩
  have hex : ∀ V ∈ 𝒱, ∃ i, V ⊆ U i := fun V hV ↦ by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := href V hV
    exact ⟨i, hi⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨∅, countable_empty, by simp [univ_eq_empty_iff.2 hX]⟩
  obtain ⟨i0, -⟩ := mem_iUnion.1 (hcov (mem_univ (Classical.arbitrary X)))
  have : Nonempty ι := ⟨i0⟩
  choose! f hf using hex
  refine ⟨f '' {V ∈ 𝒱 | ∃ W ∈ 𝒲, (V ∩ W).Nonempty}, h𝒱₀.image f, fun y _ ↦ ?_⟩
  obtain ⟨V, hV, W, hW, hyV, hVW⟩ := hcov𝒱 y
  exact mem_iUnion₂.2 ⟨f V, ⟨V, ⟨hV, W, hW, hVW⟩, rfl⟩, hf V hV hyV⟩

end PiBase
