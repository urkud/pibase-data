module

public import Mathlib
public import PiBase.Properties.SymmetrizableSpace
public import PiBase.Properties.WeaklyFirstCountableSpace

/-!
# T000626: Symmetrizable ⇒ Weakly first countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Symmetrizable ⇒ Weakly first countable -/
@[pibase topology T000626]
theorem weaklyFirstCountableSpace_of_symmetrizableSpace (X : Type*) [TopologicalSpace X]
    [SymmetrizableSpace X] :
    WeaklyFirstCountableSpace X := by
  obtain ⟨d, h0, h1, h2, hU⟩ := SymmetrizableSpace.exists_symmetric (X := X)
  refine ⟨fun x n => {y | d x y < 1 / ((n : ℝ) + 1)}, fun x => ⟨?_, fun n => ?_⟩, fun U => ?_⟩
  · intro m n hmn y hy
    refine lt_of_lt_of_le (show d x y < _ from hy) ?_
    gcongr
  · simp [(h1 x x).2 rfl]
    positivity
  · rw [hU]
    refine forall₂_congr fun x _ => ⟨fun ⟨ε, hε, hs⟩ => ?_, fun ⟨n, hn⟩ => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨n, fun y hy => hs (lt_trans hy hn)⟩
    · exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

end PiBase
