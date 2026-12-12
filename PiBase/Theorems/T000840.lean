module

public import Mathlib
public import PiBase.Properties.WeaklyFirstCountableSpace

/-!
# T000840: Weakly first countable ⇒ Sequential
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Weakly first countable ⇒ Sequential

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T840/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000840]
theorem sequentialSpace_of_weaklyFirstCountableSpace (X : Type*) [TopologicalSpace X]
    [WeaklyFirstCountableSpace X] :
    SequentialSpace X := by
  refine ⟨fun s hs => ?_⟩
  by_contra hcl
  obtain ⟨V, hV₁, hV₂⟩ := WeaklyFirstCountableSpace.exists_weakBase (X := X)
  rw [← isOpen_compl_iff, hV₂] at hcl
  simp only [Set.mem_compl_iff, not_forall, not_exists, Set.not_subset, not_not] at hcl
  obtain ⟨x, hx₁, hx₂⟩ := hcl
  choose y hy using hx₂
  refine hx₁ (hs (x := y) (p := x) (fun n => (hy n).2) ?_)
  rw [tendsto_atTop_nhds]
  intro U hx hU
  obtain ⟨N, hN⟩ := (hV₂ _ |>.mp hU) x hx
  exact ⟨N, fun n hn => hN <| (hV₁ x).1 hn (hy n).1⟩

end PiBase
