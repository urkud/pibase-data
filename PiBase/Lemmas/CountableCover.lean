module

public import Mathlib
public import PiBase.Properties.Common

/-!
# Refining countable open covers

Given a sequence of open sets `U n` covering `X` and open sets `H n` containing
`(⋃ k ≤ n, U k)ᶜ`, the sets `U 0`, `U (n + 1) ∩ H n` form an open cover refining `U`.
This is the standard way to obtain point-finite or locally finite refinements of countable
open covers (e.g. in perfect or in countably metacompact normal spaces).
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

variable {X : Type*} [TopologicalSpace X]

/-- A countable open cover of a nonempty space is the range of a sequence. -/
theorem IsOpenSetCover.exists_eq_range [Nonempty X] {𝒰 : Set (Set X)} (h𝒰 : IsOpenSetCover 𝒰)
    (hc : 𝒰.Countable) : ∃ U : ℕ → Set X, 𝒰 = range U := by
  refine hc.exists_eq_range ?_
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U, hU, -⟩ := mem_sUnion.1 (h𝒰.2 ▸ mem_univ x)
  exact ⟨U, hU⟩

/-- If `U n` is an open cover and `H n ⊇ (⋃ k ≤ n, U k)ᶜ` are open, then there is an open
cover `V n` with `V n ⊆ U n` and `V (n + 1) ⊆ H n`. -/
theorem exists_seq_refinement_subset (U H : ℕ → Set X) (hU : ∀ n, IsOpen (U n))
    (hcov : ⋃ n, U n = univ) (hH : ∀ n, IsOpen (H n)) (hUH : ∀ n, (⋃ k ≤ n, U k)ᶜ ⊆ H n) :
    ∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧ ⋃ n, V n = univ ∧ (∀ n, V n ⊆ U n) ∧
      ∀ n, V (n + 1) ⊆ H n := by
  classical
  let V : ℕ → Set X := fun n ↦ match n with
    | 0 => U 0
    | m + 1 => U (m + 1) ∩ H m
  refine ⟨V, fun n ↦ ?_, ?_, fun n ↦ ?_, fun n ↦ inter_subset_right⟩
  · cases n with
    | zero => exact hU 0
    | succ m => exact (hU _).inter (hH m)
  · refine eq_univ_of_forall fun x ↦ ?_
    have hex : ∃ n, x ∈ U n := mem_iUnion.1 (hcov ▸ mem_univ x)
    have hs := Nat.find_spec hex
    rcases h : Nat.find hex with _ | m
    · rw [h] at hs
      exact mem_iUnion.2 ⟨0, hs⟩
    · rw [h] at hs
      refine mem_iUnion.2 ⟨m + 1, hs, hUH m ?_⟩
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      intro k hk hxk
      have := Nat.find_min' hex hxk
      omega
  · cases n with
    | zero => exact subset_rfl
    | succ m => exact inter_subset_left

end PiBase
