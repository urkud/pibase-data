module

public import Mathlib
public import PiBase.Properties.CorsonCompactSpace

/-!
# T000458: Corson compact ⇒ $T_2$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Corson compact ⇒ $T_2$ -/
@[pibase topology T000458]
theorem t2Space_of_corsonCompactSpace (X : Type*) [TopologicalSpace X] [CorsonCompactSpace X] :
    T2Space X := by
  obtain ⟨Γ, f, hf, -⟩ := CorsonCompactSpace.exists_embedding (X := X)
  exact hf.t2Space

end PiBase
