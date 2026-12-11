module

public import Mathlib
public import PiBase.Properties.CountablyTightSpace

/-!
# T000185: Sequential ⇒ Countably tight
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Sequential ⇒ Countably tight -/
@[pibase topology T000185]
theorem countablyTightSpace_of_sequentialSpace (X : Type*) [TopologicalSpace X]
    [SequentialSpace X] :
    CountablyTightSpace X := by
  refine ⟨fun A p hp ↦ ?_⟩
  let C := ⋃ (D : Set X) (_ : D ⊆ A ∧ D.Countable), closure D
  have hC : IsClosed C := by
    refine IsSeqClosed.isClosed fun u q hu huq ↦ ?_
    simp only [C, mem_iUnion] at hu
    choose D hD hDu using hu
    refine mem_iUnion₂.2 ⟨⋃ n, D n, ⟨iUnion_subset fun n ↦ (hD n).1,
      countable_iUnion fun n ↦ (hD n).2⟩, ?_⟩
    exact isClosed_closure.mem_of_tendsto huq <| .of_forall fun n ↦
      closure_mono (subset_iUnion _ n) (hDu n)
  have hAC : A ⊆ C := fun a ha ↦
    mem_iUnion₂.2 ⟨{a}, ⟨singleton_subset_iff.2 ha, countable_singleton a⟩, subset_closure rfl⟩
  obtain ⟨D, hD, hpD⟩ := mem_iUnion₂.1 (closure_minimal hAC hC hp)
  exact ⟨D, hD.1, hD.2, hpD⟩


end PiBase
