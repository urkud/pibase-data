module

public import Mathlib

/-!
# Countability of Lindelöf sets
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A Lindelöf set each point of which has a countable neighborhood is countable. -/
theorem IsLindelof.countable_of_countable_nhds {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsLindelof s) (h : ∀ x ∈ s, ∃ U ∈ 𝓝 x, U.Countable) : s.Countable := by
  choose! U hU hUc using h
  obtain ⟨t, htc, hts, hst⟩ := hs.elim_nhds_subcover U hU
  exact (htc.biUnion fun x hx ↦ hUc x (hts x hx)).mono hst

end PiBase
