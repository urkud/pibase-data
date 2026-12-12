module

public import Mathlib
public import PiBase.Properties.SemimetrizableSpace

/-!
# T000616: Semimetrizable ⇒ First countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Semimetrizable ⇒ First countable -/
@[pibase topology T000616]
theorem firstCountableTopology_of_semimetrizableSpace (X : Type*) [TopologicalSpace X]
    [SemimetrizableSpace X] :
    FirstCountableTopology X := by
  obtain ⟨d, -, -, -, hd⟩ := SemimetrizableSpace.exists_semimetric (X := X)
  refine ⟨fun x => ?_⟩
  have : (𝓝 x).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ {y | d x y < 1 / ((n : ℝ) + 1)}) := by
    refine (hd x).to_hasBasis (fun ε hε => ?_) (fun n _ => ?_)
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨n, trivial, fun y hy => lt_trans hy hn⟩
    · exact ⟨1 / ((n : ℝ) + 1), by positivity, subset_rfl⟩
  exact this.isCountablyGenerated

end PiBase
