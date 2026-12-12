module

public import Mathlib
public import PiBase.Properties.HemicompactSpace
public import PiBase.Properties.MarkovKRothbergerSpace

/-!
# T000373: Hemicompact ⇒ Markov $k$-Rothberger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hemicompact ⇒ Markov $k$-Rothberger -/
@[pibase topology T000373]
theorem markovKRothbergerSpace_of_hemicompactSpace (X : Type*) [TopologicalSpace X]
    [HemicompactSpace X] :
    MarkovKRothbergerSpace X := by
  obtain ⟨K, hKc, hK⟩ := HemicompactSpace.exists_seq (X := X)
  classical
  refine ⟨⟨fun n 𝒰 ↦ if h : ∃ U ∈ 𝒰, K n ⊆ U then {h.choose} else ∅, fun n 𝒰 ↦ ?_,
    fun 𝒰 h𝒰 ↦ ⟨?_, ?_, fun C hC ↦ ?_⟩⟩⟩
  · dsimp only
    split_ifs with h
    · exact ⟨singleton_subset_iff.2 h.choose_spec.1, subsingleton_singleton⟩
    · exact ⟨empty_subset _, subsingleton_empty⟩
  · simp only [mem_iUnion]
    rintro U ⟨n, hU⟩
    split_ifs at hU with h
    · rw [mem_singleton_iff.1 hU]
      exact (h𝒰 n).1 _ h.choose_spec.1
    · exact absurd hU (notMem_empty _)
  · simp only [mem_iUnion, not_exists]
    intro n hU
    split_ifs at hU with h
    · exact (h𝒰 n).2.1 (mem_singleton_iff.1 hU ▸ h.choose_spec.1)
    · exact notMem_empty _ hU
  · obtain ⟨n, hn⟩ := hK C hC
    have h : ∃ U ∈ 𝒰 n, K n ⊆ U := (h𝒰 n).2.2 _ (hKc n)
    refine ⟨h.choose, mem_iUnion.2 ⟨n, by simp [h]⟩, hn.trans h.choose_spec.2⟩

end PiBase
