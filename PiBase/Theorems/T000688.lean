module

public import Mathlib
public import PiBase.Properties.HomogeneousSpace
public import PiBase.Properties.KCSpace
public import PiBase.Properties.MeagerSpace

/-!
# T000688: $\sigma$-compact ∧ Homogeneous ∧ KC ∧ ¬Meager ⇒ Weakly locally compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\sigma$-compact ∧ Homogeneous ∧ KC ∧ ¬Meager ⇒ Weakly locally compact -/
@[pibase topology T000688]
theorem weaklyLocallyCompactSpace_of_sigmaCompactSpace_of_homogeneousSpace_of_kcSpace_of_not_meagerSpace
    (X : Type*) [TopologicalSpace X] [SigmaCompactSpace X] [HomogeneousSpace X] [KCSpace X]
    (h : ¬MeagerSpace X) :
    WeaklyLocallyCompactSpace X := by
  have hK : ∃ n, (interior (compactCovering X n)).Nonempty := by
    by_contra hcon
    push Not at hcon
    apply h
    refine ⟨?_⟩
    rw [← iUnion_compactCovering X]
    refine isMeagre_iUnion fun n ↦ IsNowhereDense.isMeagre ?_
    have hc : IsClosed (compactCovering X n) :=
      KCSpace.isClosed_of_isCompact _ (isCompact_compactCovering X n)
    rw [IsNowhereDense, hc.closure_eq]
    exact hcon n
  obtain ⟨n, x, hx⟩ := hK
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := HomogeneousSpace.exists_homeomorph x y
  refine ⟨φ '' compactCovering X n, (isCompact_compactCovering X n).image φ.continuous, ?_⟩
  rw [← hφ]
  exact φ.isOpenMap.image_mem_nhds (mem_interior_iff_mem_nhds.1 hx)

end PiBase
