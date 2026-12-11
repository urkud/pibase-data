module

public import PiBase.Properties.Common

/-!
# Symmetrizable (P000104)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- There is a symmetric `d` (with `d x y = 0 ↔ x = y`) such that `U` is open iff it contains a
`d`-ball around each of its points. -/
@[pibase topology P000104]
class SymmetrizableSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_symmetric : ∃ d : X → X → ℝ, (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ ∀ U : Set X, IsOpen U ↔ ∀ x ∈ U, ∃ ε > 0, {y | d x y < ε} ⊆ U

end PiBase
