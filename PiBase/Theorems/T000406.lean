module

public import Mathlib
public import PiBase.Properties.PseudonormalSpace

/-!
# T000406: Pseudonormal ∧ Countable ⇒ Normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Pseudonormal ∧ Countable ⇒ Normal -/
@[pibase topology T000406]
theorem normalSpace_of_pseudonormalSpace_of_countable (X : Type*) [TopologicalSpace X]
    [PseudonormalSpace X] [Countable X] :
    NormalSpace X := by
  refine ⟨fun s t hs ht hst ↦ ?_⟩
  obtain ⟨V, hVo, hsV, hVt⟩ := PseudonormalSpace.exists_open s tᶜ (to_countable s) hs
    ht.isOpen_compl hst.subset_compl_right
  refine ⟨V, (closure V)ᶜ, hVo, isClosed_closure.isOpen_compl, hsV,
    subset_compl_comm.1 hVt, ?_⟩
  exact disjoint_compl_right.mono_left subset_closure

end PiBase
