module

public import Mathlib
public import PiBase.Properties.HereditarilyConnectedSpace
public import PiBase.Properties.WellBasedSpace
public import PiBase.Lemmas.HereditarilyConnected

/-!
# T000549: Hereditarily connected ⇒ Well-based
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily connected ⇒ Well-based -/
@[pibase topology T000549]
theorem wellBasedSpace_of_hereditarilyConnectedSpace (X : Type*) [TopologicalSpace X]
    [HereditarilyConnectedSpace X] :
    WellBasedSpace X := by
  refine ⟨fun x ↦ ⟨{U | x ∈ U ∧ IsOpen U}, (nhds_basis_opens x), ?_⟩⟩
  intro U hU V hV _
  exact HereditarilyConnectedSpace.isOpen_total hU.2 hV.2

end PiBase
