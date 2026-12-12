module

public import Mathlib
public import PiBase.Properties.HasClosedRetracts
public import PiBase.Properties.HasCofiniteTopology
public import PiBase.Lemmas.Cofinite

/-!
# T000781: Has a cofinite topology ∧ ¬Finite ⇒ ¬Has closed retracts
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a cofinite topology ∧ ¬Finite ⇒ ¬Has closed retracts -/
@[pibase topology T000781]
theorem not_hasClosedRetracts_of_hasCofiniteTopology_of_not_finite (X : Type*)
    [TopologicalSpace X] [HasCofiniteTopology X] (h : ¬Finite X) :
    ¬HasClosedRetracts X := by
  have : Infinite X := not_finite_iff_infinite.1 h
  obtain ⟨e⟩ : Nonempty (X ⊕ X ≃ X) := by
    rw [← Cardinal.eq]
    exact Cardinal.add_eq_self (Cardinal.aleph0_le_mk X)
  classical
  let g : X → X := e ∘ Sum.inl ∘ Sum.elim id id ∘ e.symm
  have hg : Continuous g := by
    refine HasCofiniteTopology.continuous_of_finite_preimage fun s hs => ?_
    have h1 : ((e ∘ Sum.inl) ⁻¹' s).Finite := hs.preimage (e.injective.comp Sum.inl_injective).injOn
    have h2 : (Sum.elim id id ⁻¹' ((e ∘ Sum.inl) ⁻¹' s)).Finite := by
      have : Sum.elim id id ⁻¹' ((e ∘ Sum.inl) ⁻¹' s) =
          Sum.inl '' ((e ∘ Sum.inl) ⁻¹' s) ∪ Sum.inr '' ((e ∘ Sum.inl) ⁻¹' s) := by
        ext (x | x) <;> simp
      rw [this]
      exact (h1.image _).union (h1.image _)
    have h3 := h2.image e
    rw [Equiv.image_eq_preimage_symm] at h3
    exact h3
  intro hret
  have hmem : ∀ x, g x ∈ Set.range (e ∘ Sum.inl) := fun x => ⟨_, rfl⟩
  have hA := hret.isClosed (Set.range (e ∘ Sum.inl))
    ⟨fun x => ⟨g x, hmem x⟩, hg.subtype_mk _, ?_⟩
  · rw [← isOpen_compl_iff, HasCofiniteTopology.isOpen_iff'] at hA
    rcases hA with hA | hA
    · obtain ⟨x⟩ := (inferInstance : Nonempty X)
      have : e (Sum.inr x) ∈ (Set.range (e ∘ Sum.inl))ᶜ := by
        rintro ⟨y, hy⟩
        exact Sum.inl_ne_inr (e.injective hy)
      rw [hA] at this
      exact this
    · have : (Set.range (e ∘ Sum.inl)).Finite := by simpa using hA
      exact (Set.infinite_range_of_injective (e.injective.comp Sum.inl_injective))
        this
  · rintro ⟨_, y, rfl⟩
    simp [g]

end PiBase
