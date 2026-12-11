module

public import PiBase.Properties.Common

/-!
# Strongly zero-dimensional (P000217)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Any two disjoint zero sets are contained in disjoint clopen sets. -/
@[pibase topology P000217]
class StronglyZeroDimensionalSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_clopen : ∀ f g : C(X, ℝ), Disjoint (f ⁻¹' {0}) (g ⁻¹' {0}) →
    ∃ U V : Set X, IsClopen U ∧ IsClopen V ∧ f ⁻¹' {0} ⊆ U ∧ g ⁻¹' {0} ⊆ V ∧ Disjoint U V

end PiBase
