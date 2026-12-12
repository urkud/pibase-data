module

public import Mathlib
public import PiBase.Properties.HereditarilyConnectedSpace
public import PiBase.Lemmas.HereditarilyConnected

/-!
# T000546: Hereditarily connected ⇒ Hyperconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily connected ⇒ Hyperconnected -/
@[pibase topology T000546]
theorem preirreducibleSpace_of_hereditarilyConnectedSpace (X : Type*) [TopologicalSpace X]
    [HereditarilyConnectedSpace X] :
    PreirreducibleSpace X := by
  refine ⟨fun u v hu hv ⟨x, _, hxu⟩ ⟨y, _, hyv⟩ ↦ ?_⟩
  rcases HereditarilyConnectedSpace.isOpen_total hu hv with h | h
  · exact ⟨x, trivial, hxu, h hxu⟩
  · exact ⟨y, trivial, h hyv, hyv⟩

end PiBase
