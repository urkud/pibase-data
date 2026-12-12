module

public import Mathlib
public import PiBase.Properties.HemicompactSpace
public import PiBase.Properties.KOmega1Space

/-!
# T000434: Hemicompact ∧ $k_1$-space ⇒ $k_{\omega,1}$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hemicompact ∧ $k_1$-space ⇒ $k_{\omega,1}$-space -/
@[pibase topology T000434]
theorem kOmega1Space_of_hemicompactSpace_of_compactlyCoherentSpace (X : Type*)
    [TopologicalSpace X] [HemicompactSpace X] [CompactlyCoherentSpace X] :
    KOmega1Space X := by
  obtain ⟨K, hK, hsub⟩ := HemicompactSpace.exists_seq (X := X)
  refine ⟨accumulate K, monotone_accumulate, isCompact_accumulate hK, ?_, ?_⟩
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, hn⟩ := hsub {x} isCompact_singleton
    exact ⟨_, ⟨n, rfl⟩, subset_accumulate (hn rfl)⟩
  · refine (CompactlyCoherentSpace.isCoherentWith (X := X)).enlarge fun C hC ↦ ?_
    obtain ⟨n, hn⟩ := hsub C hC
    exact ⟨_, ⟨n, rfl⟩, hn.trans subset_accumulate⟩

end PiBase
