module

public import Mathlib
public import PiBase.Properties.HasPointWithUniqueNeighborhood
public import PiBase.Properties.MarkovRothbergerSpace

/-!
# T000613: Has a point with a unique neighborhood ⇒ Markov Rothberger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a point with a unique neighborhood ⇒ Markov Rothberger -/
@[pibase topology T000613]
theorem markovRothbergerSpace_of_hasPointWithUniqueNeighborhood (X : Type*) [TopologicalSpace X]
    [HasPointWithUniqueNeighborhood X] :
    MarkovRothbergerSpace X := by
  obtain ⟨p, hp⟩ := HasPointWithUniqueNeighborhood.exists_nhds_eq_top (X := X)
  classical
  refine ⟨fun _ 𝒰 => if univ ∈ 𝒰 then {univ} else ∅, fun n 𝒰 => ?_, fun 𝒰 h𝒰 => ?_⟩
  · by_cases h : univ ∈ 𝒰
    · simp only [h, ite_true]
      exact ⟨by simpa using h, by simp⟩
    · simp only [h, ite_false]
      exact ⟨empty_subset _, Set.subsingleton_empty⟩
  · have hu : ∀ n, univ ∈ 𝒰 n := by
      intro n
      have : p ∈ ⋃₀ 𝒰 n := by rw [(h𝒰 n).2]; trivial
      obtain ⟨U, hU, hpU⟩ := this
      have h1 : U ∈ 𝓝 p := ((h𝒰 n).1 U hU).mem_nhds hpU
      rw [hp] at h1
      simp at h1
      rwa [h1] at hU
    have : ⋃ n, (if univ ∈ 𝒰 n then {univ} else ∅ : Set (Set X)) = {univ} := by
      simp [hu]
    rw [this]
    exact ⟨by simp [isOpen_univ], by simp⟩

end PiBase
