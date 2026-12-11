module

public import PiBase.Properties.Common

/-!
# $\alpha_3$ (P000213)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- If countably infinite sets `S n` converge to `x`, then some countably infinite
`T ⊆ ⋃ n, S n` converges to `x` and meets infinitely many `S n` in an infinite set. -/
@[pibase topology P000213]
class Alpha3Space (X : Type*) [TopologicalSpace X] : Prop where
  exists_set : ∀ (x : X) (S : ℕ → Set X), (∀ n, ConvergesTo (S n) x) →
    ∃ T ⊆ ⋃ n, S n, ConvergesTo T x ∧ {n | (T ∩ S n).Infinite}.Infinite

end PiBase
