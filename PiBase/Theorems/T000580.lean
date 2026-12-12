module

public import Mathlib
public import PiBase.Properties.LocallyCountableSpace
public import PiBase.Properties.WSpace
public import PiBase.Lemmas.WSpace

/-!
# T000580: W-space ∧ Locally countable ⇒ First countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- W-space ∧ Locally countable ⇒ First countable -/
@[pibase topology T000580]
theorem firstCountableTopology_of_wSpace_of_locallyCountableSpace (X : Type*) [TopologicalSpace X]
    [WSpace X] [LocallyCountableSpace X] :
    FirstCountableTopology X := by
  classical
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨N, ⟨hNo, hNc⟩, hxN, -⟩ :=
    (LocallyCountableSpace.isTopologicalBasis (X := X)).exists_subset_of_mem_open
    (mem_univ x) isOpen_univ
  have hNn : N ∈ 𝓝 x := hNo.mem_nhds hxN
  have : Countable N := hNc.to_subtype
  obtain ⟨σ, hσ, hwin⟩ := WSpace.exists_strategy x
  refine ⟨range (fun p : (Σ n : ℕ, Fin n → N) ↦ σ p.1 (fun i ↦ (p.2 i : X)) ∩ N), countable_range _,
    le_antisymm ?_ ?_⟩
  · refine le_generate_iff.2 ?_
    rintro _ ⟨p, rfl⟩
    exact inter_mem (hσ _ _) hNn
  · intro W hW
    by_contra hnot
    have H : ∀ (n : ℕ) (h : Fin n → N), ∃ z, z ∈ σ n (fun i ↦ (h i : X)) ∩ N ∧ z ∉ W := by
      intro n h
      by_contra hcon
      push Not at hcon
      apply hnot
      exact mem_of_superset (mem_generate_of_mem ⟨⟨n, h⟩, rfl⟩) hcon
    choose g hg1 hg2 using H
    let c : (n : ℕ) → (Fin n → X) → X := fun n h ↦
      if hh : ∀ i, h i ∈ N then g n (fun i ↦ ⟨h i, hh i⟩) else x
    obtain ⟨y, hy⟩ := exists_seq_eq_fin c
    have key : ∀ n, y n ∈ N ∧ y n ∈ σ n (fun i ↦ y i) ∧ y n ∉ W := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        have hh : ∀ i : Fin n, y i ∈ N := fun i ↦ (ih i i.2).1
        have : y n = g n (fun i ↦ ⟨y i, hh i⟩) := by rw [hy n]; simp [c, hh]
        rw [this]
        exact ⟨(hg1 n (fun i ↦ ⟨y i, hh i⟩)).2, (hg1 n (fun i ↦ ⟨y i, hh i⟩)).1,
          hg2 n (fun i ↦ ⟨y i, hh i⟩)⟩
    have := hwin y fun n ↦ (key n).2.1
    obtain ⟨n, hn⟩ := (this.eventually hW).exists
    exact (key n).2.2 hn

end PiBase
