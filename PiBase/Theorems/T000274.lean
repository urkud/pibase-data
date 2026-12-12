module

public import Mathlib
public import PiBase.Properties.OrderableSpace

/-!
# T000274: Discrete ⇒ LOTS
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Discrete ⇒ LOTS -/
@[pibase topology T000274]
theorem orderableSpace_of_discreteTopology (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    OrderableSpace X := by
  classical
  have gen : ∀ (o : LinearOrder X) (x : X), (∃ a b : X, ({x} : Set X) = Ioi a ∩ Iio b) ∨
      Set.Finite (univ : Set X) → IsOpen[Preorder.topology X] {x} := by
    intro o x h
    have hi : ∀ a : X, IsOpen[Preorder.topology X] (Ioi a) := fun a =>
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, Or.inl rfl⟩
    have hl : ∀ a : X, IsOpen[Preorder.topology X] (Iio a) := fun a =>
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, Or.inr rfl⟩
    rcases h with ⟨a, b, hab⟩ | hfin
    · rw [hab]
      exact @IsOpen.inter X (Preorder.topology X) _ _ (hi a) (hl b)
    · have : ({x} : Set X) = (⋂ y ∈ Iio x, Ioi y) ∩ ⋂ y ∈ Ioi x, Iio y := by
        ext z
        simp only [mem_inter_iff, mem_iInter, mem_Ioi, mem_Iio, mem_singleton_iff]
        constructor
        · rintro rfl
          exact ⟨fun _ h => h, fun _ h => h⟩
        · rintro ⟨h1, h2⟩
          rcases lt_trichotomy z x with h | h | h
          · exact absurd (h1 z h) (lt_irrefl z)
          · exact h
          · exact absurd (h2 z h) (lt_irrefl z)
      rw [this]
      exact @IsOpen.inter X (Preorder.topology X) _ _
        (@Set.Finite.isOpen_biInter X X (Preorder.topology X) _ _
          (hfin.subset (subset_univ _)) fun y _ => hi y)
        (@Set.Finite.isOpen_biInter X X (Preorder.topology X) _ _
          (hfin.subset (subset_univ _)) fun y _ => hl y)
  have fin : ∀ o : LinearOrder X, (∀ x : X, IsOpen[Preorder.topology X] {x}) →
      OrderableSpace X := fun o h =>
    ⟨⟨o, ⟨DiscreteTopology.eq_bot.trans (eq_bot_of_singletons_open h).symm⟩⟩⟩
  rcases finite_or_infinite X with hX | hX
  · exact fin (linearOrderOfSTO WellOrderingRel) fun x => gen _ x (Or.inr (toFinite _))
  · let _ : LinearOrder (ULift X) := linearOrderOfSTO WellOrderingRel
    obtain ⟨e⟩ : Nonempty (X ≃ ULift X × ℤ) := by
      rw [← Cardinal.eq]
      simp [Cardinal.mk_prod, Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk X)]
    let f : X → Lex (ULift X × ℤ) := fun x => toLex (e x)
    have hf : Function.Injective f := toLex.injective.comp e.injective
    refine fin (LinearOrder.lift' f hf) fun x => gen _ x (Or.inl ?_)
    refine ⟨e.symm ((e x).1, (e x).2 - 1), e.symm ((e x).1, (e x).2 + 1), ?_⟩
    ext z
    change z = x ↔ f _ < f z ∧ f z < f _
    simp only [f, Equiv.apply_symm_apply, Prod.Lex.toLex_lt_toLex]
    constructor
    · rintro rfl
      exact ⟨Or.inr ⟨rfl, by omega⟩, Or.inr ⟨rfl, by omega⟩⟩
    · rintro ⟨h1 | ⟨h1, h1'⟩, h2 | ⟨h2, h2'⟩⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
      · exact absurd (h1 ▸ h2) (lt_irrefl _)
      · exact e.injective (Prod.ext h1.symm (by omega))

end PiBase
