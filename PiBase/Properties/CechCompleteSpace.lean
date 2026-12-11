module

public import PiBase.Properties.Common

/-!
# Čech complete (P000063)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A Tychonoff space that is a $G_δ$ set in its Stone-Čech compactification (equivalently, in
some or every compactification). -/
@[pibase topology P000063]
class CechCompleteSpace (X : Type*) [TopologicalSpace X] : Prop extends T35Space X where
  isGδ_range : IsGδ (range (stoneCechUnit : X → StoneCech X))

end PiBase
