module

public import Mathlib
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.OrderableSpace
public import PiBase.Lemmas.OrdConnected

/-!
# T000722: LOTS ∧ Has multiple points ⇒ ¬Biconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- LOTS ∧ Has multiple points ⇒ ¬Biconnected -/
@[pibase topology T000722]
theorem not_biconnectedSpace_of_orderableSpace_of_nontrivial (X : Type*) [TopologicalSpace X]
    [OrderableSpace X] [Nontrivial X] :
    ¬BiconnectedSpace X := by
  intro h
  obtain ⟨lo, hlo⟩ := OrderableSpace.exists_order (X := X)
  have := h.toPreconnectedSpace
  have := denselyOrdered_of_preconnectedSpace (α := X)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  wlog hlt : p < q generalizing p q
  · exact this q p hpq.symm (lt_of_le_of_ne (not_lt.1 hlt) hpq.symm)
  obtain ⟨m, hpm, hmq⟩ := exists_between hlt
  obtain ⟨b, hpb, hbm⟩ := exists_between hpm
  obtain ⟨c, hmc, hcq⟩ := exists_between hmq
  refine h.not_partition (Iic b) (Ioi b) ?_ ?_ ?_ ?_ ?_ ?_
  · exact disjoint_left.2 fun x hx hx' => absurd hx (not_le.2 hx')
  · exact Iic_union_Ioi
  · exact isPreconnected_of_ordConnected ordConnected_Iic
  · exact isPreconnected_of_ordConnected ordConnected_Ioi
  · exact ⟨p, hpb.le, b, le_rfl, hpb.ne⟩
  · exact ⟨c, hbm.trans hmc, q, hbm.trans hmq, hcq.ne⟩

end PiBase
