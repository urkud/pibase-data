module

public import Mathlib
public import PiBase.Properties.HereditarilyConnectedSpace

/-!
# T000296: Indiscrete ⇒ Hereditarily connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Indiscrete ⇒ Hereditarily connected -/
@[pibase topology T000296]
theorem hereditarilyConnectedSpace_of_indiscreteTopology (X : Type*) [TopologicalSpace X]
    [IndiscreteTopology X] :
    HereditarilyConnectedSpace X := by
  constructor
  intro S u v hu hv _ ⟨x, hxS, hxu⟩ ⟨y, hyS, hyv⟩
  rcases (IndiscreteTopology.isOpen_iff u).1 hu with rfl | rfl
  · exact absurd hxu (notMem_empty x)
  rcases (IndiscreteTopology.isOpen_iff v).1 hv with rfl | rfl
  · exact absurd hyv (notMem_empty y)
  exact ⟨x, hxS, trivial, trivial⟩


end PiBase
