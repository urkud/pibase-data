module

public import PiBase.Properties.Common

/-!
# Cardinality less than every measurable cardinal (P000164)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

universe u

/-- A type `α` has measurable cardinality: it is uncountable and carries a free ultrafilter
closed under intersections of fewer than `#α` sets. -/
def IsMeasurableCardinalType (α : Type*) : Prop :=
  ℵ₀ < #α ∧ ∃ U : Ultrafilter α, (∀ a, ({a} : Set α) ∉ U) ∧
    ∀ S : Set (Set α), #S < #α → (∀ s ∈ S, s ∈ U) → ⋂₀ S ∈ U

/-- The cardinality of the space is less than every measurable cardinal.

It is enough to compare with measurable cardinals in the universe of `X`: a measurable cardinal
`κ ≤ #X` would be the cardinality of a subset of `X`. -/
@[pibase topology P000164]
class CardinalityLtMeasurable (X : Type u) [TopologicalSpace X] : Prop where
  lt : ∀ α : Type u, IsMeasurableCardinalType α → #X < #α

end PiBase
