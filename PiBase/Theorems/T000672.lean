module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.LocallyFiniteSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Lemmas.AlmostDiscreteSemiregular

/-!
# T000672: Almost discrete ∧ ¬Semiregular ⇒ Locally finite
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ∧ ¬Semiregular ⇒ Locally finite -/
@[pibase topology T000672]
theorem locallyFiniteSpace_of_almostDiscreteSpace_of_not_semiregularSpace (X : Type*)
    [TopologicalSpace X] [AlmostDiscreteSpace X] (h : ¬SemiregularSpace X) :
    LocallyFiniteSpace X := by
  obtain ⟨p, x, hxp, hiso, hopen, -⟩ :=
    exists_of_almostDiscreteSpace_of_not_semiregularSpace h
  refine ⟨fun y ↦ ?_⟩
  by_cases hy : y = p
  · subst hy
    exact ⟨{x, y}, hopen.mem_nhds (by simp), (finite_singleton _).insert _⟩
  · exact ⟨{y}, (hiso y hy).mem_nhds rfl, finite_singleton _⟩

end PiBase
