module

public import Mathlib
public import PiBase.Lemmas.PSpace
public import PiBase.Properties.SequentiallyDiscreteSpace

/-!
# T000416: Sequential ∧ Sequentially discrete ⇒ Discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Sequential ∧ Sequentially discrete ⇒ Discrete -/
@[pibase topology T000416]
theorem discreteTopology_of_sequentialSpace_of_sequentiallyDiscreteSpace (X : Type*)
    [TopologicalSpace X] [SequentialSpace X] [SequentiallyDiscreteSpace X] :
    DiscreteTopology X := by
  refine discreteTopology_iff_forall_isClosed.2 fun A ↦ ?_
  refine IsSeqClosed.isClosed fun u x hu hx ↦ ?_
  obtain ⟨n, hn⟩ := (SequentiallyDiscreteSpace.eventually_eq_of_tendsto hx).exists
  exact hn ▸ hu n

end PiBase
