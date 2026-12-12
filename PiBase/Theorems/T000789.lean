module

public import Mathlib
public import PiBase.Properties.HasClosedPoint
public import PiBase.Properties.WeaklyCountablyCompactSpace

/-!
# T000789: ¬Has a closed point ⇒ Weakly countably compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- ¬Has a closed point ⇒ Weakly countably compact -/
@[pibase topology T000789]
theorem weaklyCountablyCompactSpace_of_not_hasClosedPoint (X : Type*) [TopologicalSpace X]
    (h : ¬HasClosedPoint X) :
    WeaklyCountablyCompactSpace X := by
  refine ⟨fun A hA => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨a, ha⟩ := hA.nonempty
  refine h ⟨⟨a, ?_⟩⟩
  rw [← closure_subset_iff_isClosed]
  intro y hy
  by_contra hya
  have h1 := hno y
  rw [accPt_iff_nhds] at h1
  push Not at h1
  obtain ⟨U, hU, hUy⟩ := h1
  have : a ∈ U := by
    obtain ⟨b, hb1, hb2⟩ := mem_closure_iff_nhds.1 hy U hU
    rwa [mem_singleton_iff.1 hb2] at hb1
  exact hya (hUy a ⟨this, ha⟩ ▸ rfl)

end PiBase
