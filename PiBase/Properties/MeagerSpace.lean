module

public import PiBase.Properties.Common

/-!
# Meager (P000056)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The space is a countable union of nowhere dense sets. -/
@[pibase topology P000056]
class MeagerSpace (X : Type*) [TopologicalSpace X] : Prop where
  isMeagre_univ : IsMeagre (univ : Set X)

end PiBase
