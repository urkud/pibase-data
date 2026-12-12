module

public import Mathlib

/-!
# T000439: Compact ∧ Countable ⇒ Sequentially compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Compact ∧ Countable ⇒ Sequentially compact -/
@[pibase topology T000439]
theorem seqCompactSpace_of_compactSpace_of_countable (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [Countable X] :
    SeqCompactSpace X := by
  refine ⟨fun u _ ↦ ?_⟩
  by_contra hcon
  simp only [mem_univ, true_and, not_exists, not_and] at hcon
  have : Nonempty X := ⟨u 0⟩
  obtain ⟨e, he⟩ := exists_surjective_nat X
  -- If `u` has no convergent subsequence, then for each infinite `M ⊆ ℕ` and each `x`,
  -- some neighborhood of `x` misses `u k` for infinitely many `k ∈ M`.
  have hstep : ∀ M : Set ℕ, M.Infinite → ∀ x, ∃ U ∈ 𝓝 x, (M \ u ⁻¹' U).Infinite := by
    intro M hM x
    by_contra! hfin
    refine hcon x (Nat.nth (· ∈ M)) (Nat.nth_strictMono hM) ?_
    intro U hU
    rw [mem_map, ← Nat.cofinite_eq_atTop]
    refine ((hfin U hU).preimage
      ((Nat.nth_strictMono hM).injective.injOn)).subset fun k hk ↦ ?_
    exact ⟨Nat.nth_mem_of_infinite hM k, hk⟩
  choose U hU hinf using hstep
  let N : ℕ → {M : Set ℕ // M.Infinite} := fun i ↦ Nat.rec ⟨univ, infinite_univ⟩
    (fun i M ↦ ⟨M.1 \ u ⁻¹' U M.1 M.2 (e i), hinf _ _ _⟩) i
  have hN : ∀ i, (N (i + 1)).1 = (N i).1 \ u ⁻¹' U (N i).1 (N i).2 (e i) := fun i ↦ rfl
  have hanti : Antitone fun i ↦ (N i).1 :=
    antitone_nat_of_succ_le fun i ↦ by rw [hN]; exact sdiff_subset
  obtain ⟨φ, hφ, hφN⟩ := Filter.extraction_forall_of_frequently
    (P := fun i k ↦ k ∈ (N i).1) fun i ↦ Nat.frequently_atTop_iff_infinite.2 (N i).2
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_clusterPt
    (f := map (u ∘ φ) atTop) (le_principal_iff.2 univ_mem)
  obtain ⟨i, rfl⟩ := he a
  have hfreq := (mapClusterPt_iff_frequently.1 ha) _ (hU _ (N i).2 (e i))
  obtain ⟨k, hkU, hk⟩ := (hfreq.and_eventually (eventually_ge_atTop (i + 1))).exists
  have : φ k ∈ (N (i + 1)).1 := hanti hk (hφN k)
  rw [hN] at this
  exact this.2 hkU

end PiBase
