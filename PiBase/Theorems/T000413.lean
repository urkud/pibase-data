module

public import Mathlib
public import PiBase.Properties.AnticompactSpace
public import PiBase.Properties.SequentiallyDiscreteSpace

/-!
# T000413: Anticompact ∧ $T_1$ ⇒ Sequentially discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Anticompact ∧ $T_1$ ⇒ Sequentially discrete -/
@[pibase topology T000413]
theorem sequentiallyDiscreteSpace_of_anticompactSpace_of_t1Space (X : Type*) [TopologicalSpace X]
    [AnticompactSpace X] [T1Space X] :
    SequentiallyDiscreteSpace X := by
  refine ⟨fun u x hu ↦ ⟨x, ?_⟩⟩
  have hfin : (insert x (range u)).Finite :=
    AnticompactSpace.finite_of_isCompact _ hu.isCompact_insert_range
  have hc : IsClosed (insert x (range u) \ {x}) := hfin.sdiff.isClosed
  have : ∀ᶠ n in atTop, u n ∉ insert x (range u) \ {x} :=
    hu (hc.isOpen_compl.mem_nhds (by simp))
  filter_upwards [this] with n hn
  by_contra h
  exact hn ⟨mem_insert_of_mem _ (mem_range_self n), h⟩

end PiBase
