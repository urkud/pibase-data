module

public import Mathlib
public import PiBase.Properties.HereditarilyConnectedSpace
public import PiBase.Lemmas.HereditarilyConnected
public import PiBase.Lemmas.Contractible

/-!
# T000585: Hereditarily connected ∧ ¬Empty ⇒ Contractible
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily connected ∧ ¬Empty ⇒ Contractible -/
@[pibase topology T000585]
theorem contractibleSpace_of_hereditarilyConnectedSpace_of_not_isEmpty (X : Type*)
    [TopologicalSpace X] [HereditarilyConnectedSpace X] (h : ¬IsEmpty X) :
    ContractibleSpace X := by
  have : Nonempty X := not_isEmpty_iff.1 h
  exact contractibleSpace_of_specializes_total HereditarilyConnectedSpace.specializes_total

end PiBase
