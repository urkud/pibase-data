module

public import Mathlib
public import PiBase.Lemmas.PSpace
public import PiBase.Properties.CountableSetsDiscrete
public import PiBase.Properties.PSpace

/-!
# T000415: P-space ∧ $T_1$ ⇒ Countable sets are discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- P-space ∧ $T_1$ ⇒ Countable sets are discrete -/
@[pibase topology T000415]
theorem countableSetsDiscrete_of_pSpace_of_t1Space (X : Type*) [TopologicalSpace X] [PSpace X]
    [T1Space X] :
    CountableSetsDiscrete X := by
  refine ⟨fun S hS ↦ ?_⟩
  refine discreteTopology_iff_isOpen_singleton.2 fun s ↦ ?_
  have hc : IsClosed (S \ {(s : X)}) := PSpace.isClosed_of_countable (hS.mono sdiff_subset)
  refine isOpen_induced_iff.2 ⟨(S \ {(s : X)})ᶜ, hc.isOpen_compl, ?_⟩
  ext y
  simp [Subtype.ext_iff]

end PiBase
