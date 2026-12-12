module

public import Mathlib
public import PiBase.Properties.EmbedsInWGroup
public import PiBase.Theorems.T000345

/-!
# T000478: Embeds in a topological $W$-group ⇒ Completely regular
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Embeds in a topological $W$-group ⇒ Completely regular -/
@[pibase topology T000478]
theorem completelyRegularSpace_of_embedsInWGroup (X : Type*) [TopologicalSpace X]
    [EmbedsInWGroup X] :
    CompletelyRegularSpace X := by
  obtain ⟨G, _, hG, -, f, hf⟩ := EmbedsInWGroup.exists_embedding (X := X)
  have := completelyRegularSpace_of_hasGroupTopology G
  exact hf.isInducing.completelyRegularSpace

end PiBase
