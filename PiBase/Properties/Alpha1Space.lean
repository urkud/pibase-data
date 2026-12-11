module

public import PiBase.Properties.Common

/-!
# $\alpha_1$ (P000210)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- If countably infinite sets `S n` converge to `x`, then some countably infinite
`T ⊆ ⋃ n, S n` converges to `x` and contains all but finitely many points of each `S n`. -/
@[pibase topology P000210]
class Alpha1Space (X : Type*) [TopologicalSpace X] : Prop where
  exists_set : ∀ (x : X) (S : ℕ → Set X), (∀ n, ConvergesTo (S n) x) →
    ∃ T ⊆ ⋃ n, S n, ConvergesTo T x ∧ ∀ n, (S n \ T).Finite

end PiBase
