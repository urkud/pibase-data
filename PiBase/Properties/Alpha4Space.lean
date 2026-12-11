module

public import PiBase.Properties.Common

/-!
# $\alpha_4$ (P000214)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- If countably infinite sets `S n` converge to `x`, then some countably infinite
`T ⊆ ⋃ n, S n` converges to `x` and meets infinitely many `S n`. -/
@[pibase topology P000214]
class Alpha4Space (X : Type*) [TopologicalSpace X] : Prop where
  exists_set : ∀ (x : X) (S : ℕ → Set X), (∀ n, ConvergesTo (S n) x) →
    ∃ T ⊆ ⋃ n, S n, ConvergesTo T x ∧ {n | (T ∩ S n).Nonempty}.Infinite

end PiBase
