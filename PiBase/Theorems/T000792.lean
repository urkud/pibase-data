module

public import Mathlib
public import PiBase.Properties.GDeltaSpace
public import PiBase.Properties.HasCountableExtent
public import PiBase.Properties.HasCountableSpread

/-!
# T000792: Has countable extent ∧ $T_1$ ∧ $G_\delta$ space ⇒ Has countable spread
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has countable extent ∧ $T_1$ ∧ $G_\delta$ space ⇒ Has countable spread -/
@[pibase topology T000792]
theorem hasCountableSpread_of_hasCountableExtent_of_t1Space_of_gDeltaSpace (X : Type*)
    [TopologicalSpace X] [HasCountableExtent X] [T1Space X] [GDeltaSpace X] :
    HasCountableSpread X := by
  refine ⟨fun D hD => ?_⟩
  by_contra hDc
  have hU : ∀ d ∈ D, ∃ U : Set X, IsOpen U ∧ U ∩ D = {d} := by
    intro d hd
    obtain ⟨U, hUo, hUe⟩ := isOpen_induced_iff.1 (isOpen_discrete ({⟨d, hd⟩} : Set D))
    refine ⟨U, hUo, ?_⟩
    ext z
    constructor
    · rintro ⟨hzU, hzD⟩
      have : (⟨z, hzD⟩ : D) ∈ Subtype.val ⁻¹' U := hzU
      rw [hUe] at this
      exact congrArg Subtype.val this
    · rintro rfl
      have : (⟨z, hd⟩ : D) ∈ Subtype.val ⁻¹' U := hUe ▸ rfl
      exact ⟨this, hd⟩
  choose! U hUo hUD using hU
  let W : Set X := ⋃ d ∈ D, U d
  have hWo : IsOpen W := isOpen_biUnion fun d hd => hUo d hd
  have hDW : D ⊆ W := fun d hd => mem_biUnion hd (by
    have : d ∈ U d ∩ D := by rw [hUD d hd]; rfl
    exact this.1)
  obtain ⟨f, hfo, hf⟩ := isGδ_iff_eq_iInter_nat.1 (GDeltaSpace.isGδ Wᶜ hWo.isClosed_compl)
  have hWF : W = ⋃ n, (f n)ᶜ := by
    rw [← compl_iInter, ← hf, compl_compl]
  have hex : ∃ n, ¬(D ∩ (f n)ᶜ).Countable := by
    by_contra hall
    push Not at hall
    refine hDc ((countable_iUnion hall).mono ?_)
    intro d hd
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hWF ▸ hDW hd)
    exact mem_iUnion.2 ⟨n, hd, hn⟩
  obtain ⟨n, hn⟩ := hex
  let E : Set X := D ∩ (f n)ᶜ
  have hEdisc : DiscreteTopology E := DiscreteTopology.of_subset hD inter_subset_left
  have hEcl : ¬IsClosed E := fun hcl => hn (HasCountableExtent.countable E hcl hEdisc)
  rw [isClosed_iff_derivedSet_subset] at hEcl
  obtain ⟨x, hxE, hxn⟩ := not_subset.1 hEcl
  have hxcl : x ∈ (f n)ᶜ := by
    have : closure E ⊆ (f n)ᶜ := closure_minimal inter_subset_right (hfo n).isClosed_compl
    exact this (derivedSet_subset_closure _ hxE)
  obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 (hWF ▸ mem_iUnion.2 ⟨n, hxcl⟩ : x ∈ W)
  have hSfin : (U d ∩ E).Finite := by
    refine (finite_singleton d).subset ?_
    rw [← hUD d hd]
    exact fun z hz => ⟨hz.1, hz.2.1⟩
  have hxS : x ∉ U d ∩ E := fun h => hxn h.2
  have hV : U d \ (U d ∩ E) ∈ 𝓝 x :=
    (( hUo d hd).sdiff hSfin.isClosed).mem_nhds ⟨hxd, hxS⟩
  obtain ⟨y, hy, -⟩ := accPt_iff_nhds.1 hxE _ hV
  exact hy.1.2 ⟨hy.1.1, hy.2⟩

end PiBase
