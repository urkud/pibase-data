module

public import Mathlib
public import PiBase.Properties.K2HausdorffSpace
public import PiBase.Properties.WeakHausdorffSpace

/-!
# T000229: Weak Hausdorff ⇒ $k_2$-Hausdorff
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

universe u

/-- In a weak Hausdorff space, two distinct points `a`, `b` have open neighborhoods `W`, `Z`
whose intersection misses the image of a given map from a compact Hausdorff space. -/
lemma exists_open_separating {X : Type u} [TopologicalSpace X] [WeakHausdorffSpace X]
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] (u : C(K, X))
    {a b : X} (hab : a ≠ b) :
    ∃ W Z : Set X, IsOpen W ∧ IsOpen Z ∧ a ∈ W ∧ b ∈ Z ∧ ∀ k, u k ∈ W → u k ∈ Z → False := by
  have hpt : ∀ x : X, IsClosed ({x} : Set X) := fun x ↦ by
    convert WeakHausdorffSpace.isClosed_range PUnit.{u + 1} (ContinuousMap.const _ x)
    ext; simp [eq_comm]
  have himg : ∀ A : Set K, IsClosed A → IsClosed (u '' A) := fun A hA ↦ by
    have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
    have := WeakHausdorffSpace.isClosed_range A (u.comp ⟨Subtype.val, continuous_subtypeVal⟩)
    simpa [ContinuousMap.coe_comp, range_comp] using this
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := normal_separation ((hpt a).preimage u.continuous)
    ((hpt b).preimage u.continuous)
    (disjoint_left.2 fun k (h₁ : u k = a) (h₂ : u k = b) ↦ hab (h₁.symm.trans h₂))
  have key : ∀ {k} {U : Set K}, u k ∈ (u '' Uᶜ)ᶜ → k ∈ U := fun {k U} h ↦ by
    by_contra hk
    exact h ⟨k, hk, rfl⟩
  refine ⟨(u '' Uᶜ)ᶜ, (u '' Vᶜ)ᶜ, (himg _ hU.isClosed_compl).isOpen_compl,
    (himg _ hV.isClosed_compl).isOpen_compl, ?_, ?_, fun k h₁ h₂ ↦
      disjoint_left.1 hUV (key h₁) (key h₂)⟩
  · rintro ⟨k, hk, rfl⟩
    exact hk (haU rfl)
  · rintro ⟨k, hk, rfl⟩
    exact hk (hbV rfl)

/-- Weak Hausdorff ⇒ $k_2$-Hausdorff -/
@[pibase topology T000229]
theorem k2HausdorffSpace_of_weakHausdorffSpace (X : Type*) [TopologicalSpace X]
    [WeakHausdorffSpace X] :
    K2HausdorffSpace X := by
  refine ⟨fun K _ _ _ f g ↦ ?_⟩
  let u : C(K ⊕ K, X) := ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro k hk
  obtain ⟨W, Z, hW, hZ, hfW, hgZ, hWZ⟩ := exists_open_separating u hk
  refine ⟨f ⁻¹' W ∩ g ⁻¹' Z, fun k' hk' hfg ↦ hWZ (.inl k') hk'.1 ?_,
    (hW.preimage f.continuous).inter (hZ.preimage g.continuous), hfW, hgZ⟩
  change f k' ∈ Z
  rw [show f k' = g k' from hfg]
  exact hk'.2

end PiBase
