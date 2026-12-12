module

public import Mathlib
public import PiBase.Properties.CutPointSpace
public import PiBase.Properties.HasCutPoint

/-!
# T000635: Cut point space ⇒ Has a cut point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Cut point space ⇒ Has a cut point -/
@[pibase topology T000635]
theorem hasCutPoint_of_cutPointSpace (X : Type*) [TopologicalSpace X] [CutPointSpace X] :
    HasCutPoint X := by
  obtain ⟨x⟩ := CutPointSpace.nonempty (X := X)
  exact { exists_cutPoint := ⟨x, CutPointSpace.not_isPreconnected x⟩ }

end PiBase
