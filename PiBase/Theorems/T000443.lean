module

public import Mathlib
public import PiBase.Properties.FixedPointProperty

/-!
# T000443: Fixed point property ⇒ Connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Fixed point property ⇒ Connected -/
@[pibase topology T000443]
theorem preconnectedSpace_of_fixedPointProperty (X : Type*) [TopologicalSpace X]
    [FixedPointProperty X] :
    PreconnectedSpace X := by
  classical
  refine preconnectedSpace_iff_clopen.2 fun s hs ↦ ?_
  by_contra! h
  obtain ⟨a, ha⟩ := h.1
  obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem s).1 h.2
  let f : C(X, X) := ⟨fun x ↦ if x ∈ s then b else a,
    continuous_if (by simp [hs.frontier_eq]) continuousOn_const continuousOn_const⟩
  obtain ⟨x, hx⟩ := FixedPointProperty.exists_fixed f
  by_cases hxs : x ∈ s
  · have : b = x := by simpa [f, hxs] using hx
    exact hb (this ▸ hxs)
  · have : a = x := by simpa [f, hxs] using hx
    exact hxs (this ▸ ha)

end PiBase
