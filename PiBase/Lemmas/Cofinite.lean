module

public import Mathlib
public import PiBase.Properties.HasCofiniteTopology

/-!
# Helpers for spaces with the cofinite topology
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Open sets of a space with the cofinite topology: empty or cofinite. -/
theorem HasCofiniteTopology.isOpen_iff' {X : Type*} [TopologicalSpace X] [HasCofiniteTopology X]
    {s : Set X} : IsOpen s ↔ s = ∅ ∨ sᶜ.Finite := by
  have h := HasCofiniteTopology.eq_cofinite (X := X)
  rw [h]
  show (s.Nonempty → sᶜ.Finite) ↔ _
  rw [Set.nonempty_iff_ne_empty, imp_iff_not_or, not_not, or_comm]

/-- A map between cofinite-topology spaces whose preimages of finite sets are finite and
whose preimages of `∅`... is continuous. -/
theorem HasCofiniteTopology.continuous_of_finite_preimage {X Y : Type*} [TopologicalSpace X]
    [HasCofiniteTopology X] [TopologicalSpace Y] [HasCofiniteTopology Y] {f : X → Y}
    (hf : ∀ s : Set Y, s.Finite → (f ⁻¹' s).Finite) : Continuous f := by
  refine continuous_def.2 fun s hs => ?_
  rcases HasCofiniteTopology.isOpen_iff'.1 hs with rfl | h
  · simp
  · refine HasCofiniteTopology.isOpen_iff'.2 (Or.inr ?_)
    simpa [← preimage_compl] using hf _ h

/-- A space with the cofinite topology is `T₁`. -/
theorem HasCofiniteTopology.t1Space (X : Type*) [TopologicalSpace X] [HasCofiniteTopology X] :
    T1Space X :=
  ⟨fun x => isOpen_compl_iff.1 (HasCofiniteTopology.isOpen_iff'.2 (Or.inr (by simp)))⟩

/-- In a space with the cofinite topology, a Hausdorff subspace is finite. -/
theorem HasCofiniteTopology.finite_of_t2Space {X : Type*} [TopologicalSpace X]
    [HasCofiniteTopology X] (K : Set X) [T2Space K] : K.Finite := by
  by_contra hK
  have hinf : K.Infinite := hK
  obtain ⟨x, hx, y, hy, hxy⟩ := hinf.nontrivial
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ :=
    t2_separation (X := K) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (by simpa using hxy)
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hu
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hv
  have hU' : Uᶜ.Finite := (HasCofiniteTopology.isOpen_iff'.1 hU).resolve_left
    (by rintro rfl; exact absurd hxu (by simp))
  have hV' : Vᶜ.Finite := (HasCofiniteTopology.isOpen_iff'.1 hV).resolve_left
    (by rintro rfl; exact absurd hyv (by simp))
  obtain ⟨z, hzK, hz⟩ := (hinf.diff (hU'.union hV')).nonempty
  simp only [mem_union, not_or, mem_compl_iff, not_not] at hz
  have h1 : (⟨z, hzK⟩ : K) ∈ Subtype.val ⁻¹' U := hz.1
  have h2 : (⟨z, hzK⟩ : K) ∈ Subtype.val ⁻¹' V := hz.2
  exact Set.disjoint_left.1 huv h1 h2

/-- Every type with at least two elements has a permutation without fixed points. -/
theorem exists_perm_forall_ne (X : Type*) [Nontrivial X] : ∃ σ : Equiv.Perm X, ∀ x, σ x ≠ x := by
  rcases finite_or_infinite X with hX | hX
  · have := Fintype.ofFinite X
    have h2 : 2 ≤ Fintype.card X := Fintype.one_lt_card_iff_nontrivial.2 inferInstance
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card X = n + 2 := ⟨Fintype.card X - 2, by omega⟩
    let f : X ≃ Fin (n + 2) := Fintype.equivFinOfCardEq hn
    refine ⟨f.trans ((Equiv.addRight (1 : Fin (n + 2))).trans f.symm), fun x h => ?_⟩
    have h2 := congrArg f h
    simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.apply_symm_apply] at h2
    simp at h2
  · obtain ⟨e⟩ : Nonempty (X ⊕ X ≃ X) := by
      rw [← Cardinal.eq]
      exact Cardinal.add_eq_self (Cardinal.aleph0_le_mk X)
    refine ⟨e.symm.trans ((Equiv.sumComm X X).trans e), fun x h => ?_⟩
    simp only [Equiv.trans_apply] at h
    have := congrArg e.symm h
    simp only [Equiv.symm_apply_apply] at this
    rcases hx : e.symm x with a | a <;> simp [hx] at this

end PiBase
