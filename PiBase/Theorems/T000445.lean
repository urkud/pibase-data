module

public import Mathlib
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.OrderableSpace

/-!
# T000445: Compact ∧ Connected ∧ LOTS ∧ ¬Empty ⇒ Fixed point property
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Compact ∧ Connected ∧ LOTS ∧ ¬Empty ⇒ Fixed point property -/
@[pibase topology T000445]
theorem fixedPointProperty_of_compactSpace_of_preconnectedSpace_of_orderableSpace_of_not_isEmpty
    (X : Type*) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [OrderableSpace X]
    (h : ¬IsEmpty X) :
    FixedPointProperty X := by
  obtain ⟨_, _⟩ := OrderableSpace.exists_order (X := X)
  have hne : (univ : Set X).Nonempty := by
    have := not_isEmpty_iff.1 h; exact univ_nonempty
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isGreatest hne
  obtain ⟨l, -, hl⟩ := isCompact_univ.exists_isLeast hne
  refine ⟨fun f ↦ ?_⟩
  have h1 : IsClosed {x | f x ≤ x} := isClosed_le f.continuous continuous_id
  have h2 : IsClosed {x | x ≤ f x} := isClosed_le continuous_id f.continuous
  obtain ⟨x, -, hx1, hx2⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _ h1 h2
    (by intro x _; exact le_total (f x) x) ⟨m, trivial, hm (mem_univ _)⟩
    ⟨l, trivial, hl (mem_univ _)⟩
  exact ⟨x, le_antisymm hx1 hx2⟩

end PiBase
