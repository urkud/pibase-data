module

public import Mathlib
public import PiBase.Properties.HereditarilyParacompactSpace

/-!
# T000747: Noetherian ⇒ Hereditarily paracompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Noetherian ⇒ Hereditarily paracompact -/
@[pibase topology T000747]
theorem hereditarilyParacompactSpace_of_noetherianSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] :
    HereditarilyParacompactSpace X :=
  ⟨fun _ ↦ inferInstance⟩

end PiBase
