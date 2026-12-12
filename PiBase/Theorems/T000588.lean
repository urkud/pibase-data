module

public import Mathlib
public import PiBase.Properties.CardinalityGeThree
public import PiBase.Properties.HasCutPoint
public import PiBase.Properties.OrderableSpace

/-!
# T000588: Connected ∧ LOTS ∧ Cardinality $\geq 3$ ⇒ Has a cut point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Connected ∧ LOTS ∧ Cardinality $\geq 3$ ⇒ Has a cut point -/
@[pibase topology T000588]
theorem hasCutPoint_of_preconnectedSpace_of_orderableSpace_of_cardinalityGeThree (X : Type*)
    [TopologicalSpace X] [PreconnectedSpace X] [OrderableSpace X] [CardinalityGeThree X] :
    HasCutPoint X := by
  obtain ⟨inst, hord⟩ := OrderableSpace.exists_order (X := X)
  have h3 := CardinalityGeThree.le (X := X)
  obtain ⟨a⟩ : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h3
  obtain ⟨b, hb, -⟩ := Cardinal.exists_ne_ne_of_three_le h3 a a
  obtain ⟨c, hc1, hc2⟩ := Cardinal.exists_ne_ne_of_three_le h3 a b
  have : ∃ l m u : X, l < m ∧ m < u := by
    rcases lt_or_gt_of_ne hb with h1 | h1 <;> rcases lt_or_gt_of_ne hc1 with h2 | h2 <;>
      rcases lt_or_gt_of_ne hc2 with h4 | h4 <;>
      first
      | (refine ⟨a, b, c, ?_, ?_⟩ <;> order)
      | (refine ⟨a, c, b, ?_, ?_⟩ <;> order)
      | (refine ⟨b, a, c, ?_, ?_⟩ <;> order)
      | (refine ⟨b, c, a, ?_, ?_⟩ <;> order)
      | (refine ⟨c, a, b, ?_, ?_⟩ <;> order)
      | (refine ⟨c, b, a, ?_, ?_⟩ <;> order)
  obtain ⟨l, m, u, hl, hu⟩ := this
  refine { exists_cutPoint := ⟨m, fun hc ↦ ?_⟩ }
  have := hc.subset_left_of_subset_union (u := Iio m) (v := Ioi m) isOpen_Iio isOpen_Ioi
    (disjoint_left.2 fun x hx hx' ↦ lt_asymm hx hx') (fun x hx ↦ ?_) ⟨l, ne_of_lt hl, hl⟩
  · exact lt_asymm hu (this (ne_of_gt hu))
  · rcases lt_or_gt_of_ne hx with h | h
    exacts [Or.inl h, Or.inr h]

end PiBase
