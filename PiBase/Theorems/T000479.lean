module

public import Mathlib
public import PiBase.Properties.EmbedsInWGroup
public import PiBase.Lemmas.WSpace
public import PiBase.Properties.WSpace

/-!
# T000479: Embeds in a topological $W$-group ⇒ W-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Embeds in a topological $W$-group ⇒ W-space -/
@[pibase topology T000479]
theorem wSpace_of_embedsInWGroup (X : Type*) [TopologicalSpace X] [EmbedsInWGroup X] :
    WSpace X := by
  obtain ⟨G, _, -, _, f, hf⟩ := EmbedsInWGroup.exists_embedding (X := X)
  exact WSpace.of_isInducing hf.isInducing

end PiBase
