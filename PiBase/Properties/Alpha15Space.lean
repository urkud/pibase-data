module

public import PiBase.Properties.Common

/-!
# $\alpha_{1.5}$ (P000211)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- If pairwise disjoint countably infinite sets `S n` converge to `x`, then some countably
infinite `T ⊆ ⋃ n, S n` converges to `x` and contains all but finitely many points of `S n` for
infinitely many `n`. -/
@[pibase topology P000211]
class Alpha15Space (X : Type*) [TopologicalSpace X] : Prop where
  exists_set : ∀ (x : X) (S : ℕ → Set X), (∀ n, ConvergesTo (S n) x) →
    (Pairwise fun i j ↦ Disjoint (S i) (S j)) →
    ∃ T ⊆ ⋃ n, S n, ConvergesTo T x ∧ {n | (S n \ T).Finite}.Infinite

end PiBase
