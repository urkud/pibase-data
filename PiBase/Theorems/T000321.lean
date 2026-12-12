module

public import Mathlib
public import PiBase.Properties.HemicompactSpace
public import PiBase.Properties.KOmega1Space

/-!
# T000321: $k_{\omega,1}$-space ⇒ Hemicompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $k_{\omega,1}$-space ⇒ Hemicompact -/
@[pibase topology T000321]
theorem hemicompactSpace_of_kOmega1Space (X : Type*) [TopologicalSpace X] [KOmega1Space X] :
    HemicompactSpace X := by
  obtain ⟨K, hmono, hK, hcov, hcoh⟩ := KOmega1Space.exists_seq (X := X)
  -- `E n` is the intersection of all open sets containing `K n`
  set E : ℕ → Set X := fun n ↦ {y | ∀ U, IsOpen U → K n ⊆ U → y ∈ U} with hE
  have hKE : ∀ n, K n ⊆ E n := fun n y hy U _ hU ↦ hU hy
  refine ⟨E, fun n ↦ ?_, fun C hC ↦ ?_⟩
  · refine isCompact_of_finite_subcover fun U hUo hsub ↦ ?_
    obtain ⟨t, ht⟩ := (hK n).elim_finite_subcover U hUo ((hKE n).trans hsub)
    exact ⟨t, fun y hy ↦ hy _ (isOpen_biUnion fun i _ ↦ hUo i) ht⟩
  by_contra hne
  push Not at hne
  have hx : ∀ n, ∃ x ∈ C, ∃ U, IsOpen U ∧ K n ⊆ U ∧ x ∉ U := fun n ↦ by
    obtain ⟨x, hxC, hxE⟩ := not_subset.1 (hne n)
    simp only [hE, mem_ofPred_eq, not_forall] at hxE
    obtain ⟨U, hU, hKU, hxU⟩ := hxE
    exact ⟨x, hxC, U, hU, hKU, hxU⟩
  choose x hxC U hUo hKU hxU using hx
  have key : ∀ m k y, m ≤ k → y ∈ K m → y ∉ closure {x k} := fun m k y hmk hy hcl ↦ by
    obtain ⟨z, hz, hzU⟩ := mem_closure_iff.1 hcl (U k) (hUo k) (hKU k (hmono hmk hy))
    exact hxU k (mem_singleton_iff.1 hzU ▸ hz)
  set F : ℕ → Set X := fun n ↦ ⋃ k ≥ n, closure {x k} with hF
  have hFc : ∀ n, IsClosed (F n) := fun n ↦ by
    refine hcoh.isClosed_iff.2 ?_
    rintro _ ⟨m, rfl⟩
    have : ((↑) ⁻¹' F n : Set (K m)) =
        (↑) ⁻¹' (⋃ k ∈ Finset.Ico n m, closure {x k}) := by
      ext ⟨y, hy⟩
      simp only [hF, mem_preimage, mem_iUnion, Finset.mem_Ico, exists_prop]
      constructor
      · rintro ⟨k, hk, hyk⟩
        exact ⟨k, ⟨hk, lt_of_not_ge fun hmk ↦ key m k y hmk hy hyk⟩, hyk⟩
      · rintro ⟨k, ⟨hk, -⟩, hyk⟩
        exact ⟨k, hk, hyk⟩
    rw [this]
    exact (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure).preimage continuous_subtypeVal
  have hCW : C ⊆ ⋃ n, (F n)ᶜ := fun y _ ↦ by
    obtain ⟨_, ⟨m, rfl⟩, hym⟩ := (sUnion_eq_univ_iff.1 hcov) y
    refine mem_iUnion.2 ⟨m, ?_⟩
    simp only [hF, mem_compl_iff, mem_iUnion, not_exists]
    exact fun k hk ↦ key m k y hk hym
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover _ (fun n ↦ (hFc n).isOpen_compl) hCW
  obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 (ht (hxC (t.sup id)))
  exact hxn (mem_iUnion₂.2 ⟨t.sup id, Finset.le_sup (f := id) hn, subset_closure rfl⟩)

end PiBase
