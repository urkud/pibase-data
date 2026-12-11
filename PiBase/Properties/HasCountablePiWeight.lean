module

public import PiBase.Properties.Common

/-!
# Has countable $\pi$-weight (P000243)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- There is a countable π-base: a countable family of nonempty open sets such that every
nonempty open set contains one of them. -/
@[pibase topology P000243]
class HasCountablePiWeight (X : Type*) [TopologicalSpace X] : Prop where
  exists_piBase : ∃ 𝒱 : Set (Set X), 𝒱.Countable ∧ (∀ V ∈ 𝒱, IsOpen V ∧ V.Nonempty) ∧
    ∀ U, IsOpen U → U.Nonempty → ∃ V ∈ 𝒱, V ⊆ U

end PiBase
