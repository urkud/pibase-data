module

public import Mathlib
public import PiBase.Properties.CountableChainCondition

/-!
# T000021: Separable ⇒ Countable chain condition
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Separable ⇒ Countable chain condition -/
@[pibase topology T000021]
theorem countableChainCondition_of_separableSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] :
    CountableChainCondition X :=
  ⟨fun _ h𝒰 hd ↦ hd.countable_of_isOpen (fun U hU ↦ (h𝒰 U hU).1) fun U hU ↦ (h𝒰 U hU).2⟩

end PiBase
