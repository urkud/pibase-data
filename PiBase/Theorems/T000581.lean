module

public import Mathlib
public import PiBase.Properties.WSpace
public import PiBase.Lemmas.WSpace

/-!
# T000581: W-space ∧ Regular ∧ Separable ⇒ First countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- W-space ∧ Regular ∧ Separable ⇒ First countable -/
@[pibase topology T000581]
theorem firstCountableTopology_of_wSpace_of_regularSpace_of_separableSpace (X : Type*)
    [TopologicalSpace X] [WSpace X] [RegularSpace X] [TopologicalSpace.SeparableSpace X] :
    FirstCountableTopology X := by
  classical
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hDc.to_subtype
  obtain ⟨σ, hσ, hwin⟩ := WSpace.exists_strategy x
  refine ⟨range (fun p : (Σ n : ℕ, Fin n → D) ↦ interior (σ p.1 (fun i ↦ (p.2 i : X)))),
    countable_range _, le_antisymm ?_ ?_⟩
  · refine le_generate_iff.2 ?_
    rintro _ ⟨p, rfl⟩
    exact interior_mem_nhds.2 (hσ _ _)
  · intro W hW
    by_contra hnot
    obtain ⟨W', ⟨hW'n, hW'c⟩, hW'W⟩ := (closed_nhds_basis x).mem_iff.1 hW
    have H : ∀ (n : ℕ) (h : Fin n → D), ∃ z, z ∈ D ∧ z ∈ interior (σ n (fun i ↦ (h i : X))) ∧
        z ∉ W' := by
      intro n h
      by_contra hcon
      push Not at hcon
      have hempty : interior (σ n (fun i ↦ (h i : X))) ∩ W'ᶜ = ∅ := by
        by_contra hne
        obtain ⟨z, hz, hzD⟩ := hDd.inter_open_nonempty _
          (isOpen_interior.inter hW'c.isOpen_compl) (ne_empty_iff_nonempty.1 hne)
        exact hz.2 (hcon z hzD hz.1)
      apply hnot
      refine mem_of_superset (mem_generate_of_mem ⟨⟨n, h⟩, rfl⟩) fun z hz ↦ hW'W ?_
      by_contra hzW
      exact (eq_empty_iff_forall_notMem.1 hempty) z ⟨hz, hzW⟩
    choose g hg0 hg1 hg2 using H
    let c : (n : ℕ) → (Fin n → X) → X := fun n h ↦
      if hh : ∀ i, h i ∈ D then g n (fun i ↦ ⟨h i, hh i⟩) else x
    obtain ⟨y, hy⟩ := exists_seq_eq_fin c
    have key : ∀ n, y n ∈ D ∧ y n ∈ σ n (fun i ↦ y i) ∧ y n ∉ W' := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        have hh : ∀ i : Fin n, y i ∈ D := fun i ↦ (ih i i.2).1
        have : y n = g n (fun i ↦ ⟨y i, hh i⟩) := by rw [hy n]; simp [c, hh]
        rw [this]
        exact ⟨hg0 n (fun i ↦ ⟨y i, hh i⟩), interior_subset (hg1 n (fun i ↦ ⟨y i, hh i⟩)),
          hg2 n (fun i ↦ ⟨y i, hh i⟩)⟩
    have := hwin y fun n ↦ (key n).2.1
    obtain ⟨n, hn⟩ := (this.eventually hW'n).exists
    exact (key n).2.2 hn

end PiBase
