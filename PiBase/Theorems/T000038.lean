module

public import Mathlib
public import PiBase.Properties.PrepathConnectedSpace
public import PiBase.Properties.UltraconnectedSpace

/-!
# T000038: Ultraconnected ⇒ Path connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultraconnected ⇒ Path connected -/
@[pibase topology T000038]
theorem prepathConnectedSpace_of_ultraconnectedSpace (X : Type*) [TopologicalSpace X]
    [UltraconnectedSpace X] :
    PrepathConnectedSpace X := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨z, hxz, hyz⟩ := UltraconnectedSpace.inter_nonempty _ _ isClosed_closure
    isClosed_closure (singleton_nonempty x).closure (singleton_nonempty y).closure
  rw [← specializes_iff_mem_closure] at hxz hyz
  exact (joinedIn_univ.1 (hxz.joinedIn (mem_univ x) (mem_univ z))).trans
    (joinedIn_univ.1 (hyz.joinedIn (mem_univ y) (mem_univ z))).symm

end PiBase
