module

public import Mathlib
public import PiBase.Lemmas.Cofinite
public import PiBase.Properties.HasCofiniteTopology
public import PiBase.Properties.TorontoSpace

/-!
# T000816: Has a cofinite topology ⇒ Toronto
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a cofinite topology ⇒ Toronto -/
@[pibase topology T000816]
theorem torontoSpace_of_hasCofiniteTopology (X : Type*) [TopologicalSpace X]
    [HasCofiniteTopology X] :
    TorontoSpace X := by
  refine ⟨fun Y hY => ?_⟩
  have : HasCofiniteTopology Y := by
    refine ⟨?_⟩
    ext s
    rw [show IsOpen[TopologicalSpace.cofinite] s ↔ s = ∅ ∨ sᶜ.Finite from by
      show (s.Nonempty → sᶜ.Finite) ↔ _
      rw [← Set.ne_empty_iff_nonempty, imp_iff_not_or, not_not, or_comm]]
    show IsOpen s ↔ _
    rw [isOpen_induced_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases HasCofiniteTopology.isOpen_iff'.1 ht with rfl | h
      · simp
      · rw [← Set.preimage_compl] at *
        exact Or.inr (h.preimage Subtype.val_injective.injOn)
    · rintro (rfl | h)
      · exact ⟨∅, HasCofiniteTopology.isOpen_iff'.2 (Or.inl rfl), by simp⟩
      · refine ⟨(Subtype.val : Y → X) '' s ∪ (Set.range (Subtype.val : Y → X))ᶜ,
          HasCofiniteTopology.isOpen_iff'.2 (Or.inr ?_), ?_⟩
        · have : ((Subtype.val : Y → X) '' s ∪ (Set.range (Subtype.val : Y → X))ᶜ)ᶜ =
              Subtype.val '' sᶜ := by
            ext x
            simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_image, Set.mem_range, not_or,
              not_not]
            constructor
            · rintro ⟨h1, ⟨y, rfl⟩⟩
              exact ⟨y, fun hy => h1 ⟨y, hy, rfl⟩, rfl⟩
            · rintro ⟨y, hy, rfl⟩
              exact ⟨fun ⟨z, hz, hzy⟩ => hy (Subtype.val_injective hzy ▸ hz), ⟨y, rfl⟩⟩
          rw [this]; exact h.image _
        · ext y; simp
  obtain ⟨e⟩ := Cardinal.eq.1 hY
  exact ⟨{ e with
    continuous_toFun := HasCofiniteTopology.continuous_of_finite_preimage fun s hs =>
      hs.preimage (e.injective.injOn)
    continuous_invFun := HasCofiniteTopology.continuous_of_finite_preimage fun s hs =>
      hs.preimage (e.symm.injective.injOn) }⟩

end PiBase
