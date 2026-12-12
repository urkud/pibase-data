module

public import Mathlib
public import PiBase.Properties.MarkovRothbergerSpace

/-!
# T000612: Alexandrov ∧ Lindelöf ⇒ Markov Rothberger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Alexandrov ∧ Lindelöf ⇒ Markov Rothberger -/
@[pibase topology T000612]
theorem markovRothbergerSpace_of_alexandrovDiscrete_of_lindelofSpace (X : Type*)
    [TopologicalSpace X] [AlexandrovDiscrete X] [LindelofSpace X] :
    MarkovRothbergerSpace X := by
  classical
  obtain ⟨t, htc, hcov⟩ := (isLindelof_univ (X := X)).elim_countable_subcover
    (fun x : X => nhdsKer {x}) (fun x => isOpen_nhdsKer)
    (fun x _ => mem_iUnion.2 ⟨x, subset_nhdsKer rfl⟩)
  rcases t.eq_empty_or_nonempty with rfl | ht
  · have hX : IsEmpty X := ⟨fun x => by simpa using hcov (mem_univ x)⟩
    refine ⟨⟨fun _ _ => ∅, fun n 𝒰 => ⟨empty_subset _, subsingleton_empty⟩, fun 𝒰 h𝒰 => ?_⟩⟩
    refine ⟨by simp, ?_⟩
    simp [univ_eq_empty_iff.2 hX]
  obtain ⟨d, hd⟩ := htc.exists_eq_range ht
  refine ⟨⟨fun n 𝒰 => if h : ∃ U ∈ 𝒰, d n ∈ U then {h.choose} else ∅,
    fun n 𝒰 => ?_, fun 𝒰 h𝒰 => ?_⟩⟩
  · by_cases h : ∃ U ∈ 𝒰, d n ∈ U
    · beta_reduce; simp only [h, ↓reduceDIte]
      exact ⟨singleton_subset_iff.2 h.choose_spec.1, subsingleton_singleton⟩
    · beta_reduce; simp only [h, ↓reduceDIte]
      exact ⟨empty_subset _, subsingleton_empty⟩
  · have hex : ∀ n, ∃ U ∈ 𝒰 n, d n ∈ U := by
      intro n
      have : d n ∈ ⋃₀ 𝒰 n := by rw [(h𝒰 n).2]; trivial
      simpa using this
    have hsub : ∀ n, (if h : ∃ U ∈ 𝒰 n, d n ∈ U then ({h.choose} : Set (Set X)) else ∅)
        = {(hex n).choose} := by
      intro n
      simp only [hex n, ↓reduceDIte]
    refine ⟨?_, ?_⟩
    · intro U hU
      simp only [mem_iUnion, hsub, mem_singleton_iff] at hU
      obtain ⟨n, rfl⟩ := hU
      exact (h𝒰 n).1 _ (hex n).choose_spec.1
    · refine eq_univ_of_forall fun x => ?_
      have hx : x ∈ ⋃ i ∈ range d, nhdsKer {i} := by rw [← hd]; exact hcov (mem_univ x)
      simp only [mem_iUnion] at hx
      obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := hx
      have hmem : x ∈ (hex n).choose :=
        nhdsKer_subset_iff.2 ⟨_, (h𝒰 n).1 _ (hex n).choose_spec.1,
          singleton_subset_iff.2 (hex n).choose_spec.2, subset_rfl⟩ hxn
      refine ⟨(hex n).choose, ?_, hmem⟩
      simp only [mem_iUnion, hsub]
      exact ⟨n, rfl⟩

end PiBase
