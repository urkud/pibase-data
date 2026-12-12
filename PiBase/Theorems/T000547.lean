module

public import Mathlib
public import PiBase.Properties.HereditarilyConnectedSpace
public import PiBase.Lemmas.HereditarilyConnected

/-!
# T000547: Hereditarily connected ⇒ Completely normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily connected ⇒ Completely normal -/
@[pibase topology T000547]
theorem completelyNormalSpace_of_hereditarilyConnectedSpace (X : Type*) [TopologicalSpace X]
    [HereditarilyConnectedSpace X] :
    CompletelyNormalSpace X := by
  refine ⟨fun s t hst hts ↦ ?_⟩
  rcases HereditarilyConnectedSpace.isClosed_total (isClosed_closure (s := s))
    (isClosed_closure (s := t)) with h | h
  · have : s = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      hts.notMem_of_mem_left hx (h (subset_closure hx))
    simp [this]
  · have : t = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      hst.notMem_of_mem_left (h (subset_closure hx)) hx
    simp [this]

end PiBase
