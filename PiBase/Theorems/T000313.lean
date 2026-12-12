module

public import Mathlib
public import PiBase.Properties.CountableChainCondition

/-!
# T000313: Hyperconnected ⇒ Countable chain condition
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hyperconnected ⇒ Countable chain condition -/
@[pibase topology T000313]
theorem countableChainCondition_of_preirreducibleSpace (X : Type*) [TopologicalSpace X]
    [PreirreducibleSpace X] :
    CountableChainCondition X := by
  refine ⟨fun 𝒰 h𝒰 hd ↦ Set.Subsingleton.countable ?_⟩
  intro U hU V hV
  by_contra hne
  obtain ⟨x, hxU, hxV⟩ := nonempty_preirreducible_inter (h𝒰 U hU).1 (h𝒰 V hV).1
    (h𝒰 U hU).2 (h𝒰 V hV).2
  exact (hd hU hV hne).le_bot ⟨hxU, hxV⟩

end PiBase
