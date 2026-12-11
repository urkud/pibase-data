module

public import PiBase.Properties.Common
public import PiBase.Properties.HasCountableNetwork

/-!
# Cosmic (P000074)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A regular $T_0$ space with a countable network. -/
@[pibase topology P000074]
class CosmicSpace (X : Type*) [TopologicalSpace X] : Prop extends T3Space X, HasCountableNetwork X

end PiBase
