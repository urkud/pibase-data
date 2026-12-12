module

public import Mathlib
public import PiBase.Properties.DevelopableSpace

/-!
# T000710: Developable ⇒ First countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Developable ⇒ First countable

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T710/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000710]
theorem firstCountableTopology_of_developableSpace (X : Type*) [TopologicalSpace X]
    [DevelopableSpace X] :
    FirstCountableTopology X := by
  obtain ⟨𝒰, -, h⟩ := DevelopableSpace.exists_development (X := X)
  exact ⟨fun x ↦ (h x).isCountablyGenerated⟩

end PiBase
