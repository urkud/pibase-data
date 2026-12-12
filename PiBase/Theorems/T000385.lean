module

public import Mathlib
public import PiBase.Properties.RealcompactSpace

/-!
# T000385: Realcompact ⇒ $T_{3 \frac{1}{2}}$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Realcompact ⇒ $T_{3 \frac{1}{2}}$ -/
@[pibase topology T000385]
theorem t35Space_of_realcompactSpace (X : Type*) [TopologicalSpace X] [RealcompactSpace X] :
    T35Space X := by
  obtain ⟨Γ, f, hf⟩ := RealcompactSpace.exists_closedEmbedding (X := X)
  exact hf.isEmbedding.t35Space

end PiBase
