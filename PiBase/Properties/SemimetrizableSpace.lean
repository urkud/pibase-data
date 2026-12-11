module

public import PiBase.Properties.Common

/-!
# Semimetrizable (P000102)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- There is a semimetric (a symmetric `d` with `d x y = 0 ↔ x = y`) whose balls around each
point form a neighborhood base at that point. -/
@[pibase topology P000102]
class SemimetrizableSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_semimetric : ∃ d : X → X → ℝ, (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ ∀ x, (𝓝 x).HasBasis (fun ε ↦ 0 < ε) (fun ε ↦ {y | d x y < ε})

end PiBase
