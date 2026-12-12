module

public import Mathlib
public import PiBase.Lemmas.PSpace
public import PiBase.Properties.SequentiallyDiscreteSpace
public import PiBase.Properties.USSpace

/-!
# T000414: Sequentially discrete ⇒ US
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Sequentially discrete ⇒ US -/
@[pibase topology T000414]
theorem usSpace_of_sequentiallyDiscreteSpace (X : Type*) [TopologicalSpace X]
    [SequentiallyDiscreteSpace X] :
    USSpace X := by
  refine ⟨fun u x y hx hy ↦ ?_⟩
  obtain ⟨n, hn1, hn2⟩ := ((SequentiallyDiscreteSpace.eventually_eq_of_tendsto hx).and
    (SequentiallyDiscreteSpace.eventually_eq_of_tendsto hy)).exists
  exact hn1.symm.trans hn2

end PiBase
