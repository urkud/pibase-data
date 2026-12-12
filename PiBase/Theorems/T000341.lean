module

public import Mathlib
public import PiBase.Properties.MarkovRothbergerSpace

/-!
# T000341: Countable ⇒ Markov Rothberger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable ⇒ Markov Rothberger -/
@[pibase topology T000341]
theorem markovRothbergerSpace_of_countable (X : Type*) [TopologicalSpace X] [Countable X] :
    MarkovRothbergerSpace X := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨⟨fun _ _ ↦ ∅, fun _ _ ↦ ⟨empty_subset _, subsingleton_empty⟩, fun 𝒰 _ ↦ ?_⟩⟩
    simp [IsOpenSetCover, Set.univ_eq_empty_iff.2 hX]
  obtain ⟨f, hf⟩ := exists_surjective_nat X
  classical
  let σ : ℕ → Set (Set X) → Set (Set X) := fun n 𝒰 ↦
    if h : ∃ U ∈ 𝒰, f n ∈ U then {h.choose} else ∅
  refine ⟨⟨σ, fun n 𝒰 ↦ ?_, fun 𝒰 h𝒰 ↦ ⟨?_, ?_⟩⟩⟩
  · simp only [σ]
    split_ifs with h
    · exact ⟨singleton_subset_iff.2 h.choose_spec.1, subsingleton_singleton⟩
    · exact ⟨empty_subset _, subsingleton_empty⟩
  · intro U hU
    obtain ⟨n, hn⟩ := mem_iUnion.1 hU
    simp only [σ] at hn
    split_ifs at hn with h
    · rw [mem_singleton_iff.1 hn]; exact (h𝒰 n).1 _ h.choose_spec.1
    · exact absurd hn (notMem_empty _)
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, rfl⟩ := hf x
    have h : ∃ U ∈ 𝒰 n, f n ∈ U := by
      have := (h𝒰 n).2 ▸ mem_univ (f n)
      simpa using this
    refine ⟨h.choose, mem_iUnion.2 ⟨n, ?_⟩, h.choose_spec.2⟩
    simp only [σ, dite_eq_left h, mem_singleton_iff]

end PiBase
