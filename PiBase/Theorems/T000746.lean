module

public import Mathlib
public import PiBase.Properties.HereditarilyCollectionwiseNormalSpace
public import PiBase.Properties.HereditarilyParacompactSpace
public import PiBase.Theorems.T000214
public import PiBase.Theorems.T000453
public import PiBase.Theorems.T000648

/-!
# T000746: $R_1$ ∧ Hereditarily paracompact ⇒ Hereditarily collectionwise normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $R_1$ ∧ Hereditarily paracompact ⇒ Hereditarily collectionwise normal -/
@[pibase topology T000746]
theorem hereditarilyCollectionwiseNormalSpace_of_r1Space_of_hereditarilyParacompactSpace
    (X : Type*) [TopologicalSpace X] [R1Space X] [HereditarilyParacompactSpace X] :
    HereditarilyCollectionwiseNormalSpace X := by
  refine ⟨fun S => ?_⟩
  have := HereditarilyParacompactSpace.paracompact (X := X) S
  have : FullyNormalSpace S := fullyNormalSpace_of_normalSpace_of_paracompactSpace S
  have : StronglyCollectionwiseNormalSpace S :=
    stronglyCollectionwiseNormalSpace_of_fullyNormalSpace S
  exact collectionwiseNormalSpace_of_stronglyCollectionwiseNormalSpace S

end PiBase
