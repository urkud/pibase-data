module

public import PiBase.Properties.Common

/-!
# Cozero complemented (P000061)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every cozero set `U` has a cozero set `V` disjoint from it such that `U ∪ V` is dense. -/
@[pibase topology P000061]
class CozeroComplementedSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_complement : ∀ f : C(X, ℝ), ∃ g : C(X, ℝ),
    Disjoint {x | f x ≠ 0} {x | g x ≠ 0} ∧ Dense ({x | f x ≠ 0} ∪ {x | g x ≠ 0})

end PiBase
