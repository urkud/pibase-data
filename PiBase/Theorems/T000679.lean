module

public import Mathlib
public import PiBase.Properties.HasClosedPoint
public import PiBase.Properties.HasPointWithUniqueNeighborhood
public import PiBase.Properties.PseudonormalSpace

/-!
# T000679: Hyperconnected ∧ ¬Has a point with a unique neighborhood ∧ Has a closed point ⇒
  ¬Pseudonormal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hyperconnected ∧ ¬Has a point with a unique neighborhood ∧ Has a closed point ⇒ ¬Pseudonormal -/
@[pibase topology T000679]
theorem not_pseudonormalSpace_of_preirreducibleSpace_of_not_hasPointWithUniqueNeighborhood_of_hasClosedPoint
    (X : Type*) [TopologicalSpace X] [PreirreducibleSpace X]
    (h : ¬HasPointWithUniqueNeighborhood X) [HasClosedPoint X] :
    ¬PseudonormalSpace X := by
  intro hps
  obtain ⟨p, hp⟩ := HasClosedPoint.exists_isClosed (X := X)
  have : ∃ s ∈ 𝓝 p, s ≠ univ := by
    by_contra hcon
    push Not at hcon
    apply h
    refine ⟨p, ?_⟩
    ext s
    simp only [Filter.mem_top]
    exact ⟨fun hs ↦ hcon s hs, fun hs ↦ hs ▸ univ_mem⟩
  obtain ⟨s, hs, hsne⟩ := this
  obtain ⟨V, hVo, hpV, hVs⟩ := PseudonormalSpace.exists_open {p} (interior s)
    (countable_singleton p) hp isOpen_interior
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hs))
  have hd : Dense V := hVo.dense ⟨p, hpV (mem_singleton p)⟩
  apply hsne
  refine eq_univ_of_univ_subset ?_
  rw [← hd.closure_eq]
  exact hVs.trans (interior_subset)

end PiBase
