module

public import PiBase.Properties.Common

/-!
# $\alpha_2$ (P000212)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- If countably infinite sets `S n` converge to `x`, then some countably infinite
`T ⊆ ⋃ n, S n` converges to `x` and meets each `S n` in an infinite set. -/
@[pibase topology P000212]
class Alpha2Space (X : Type*) [TopologicalSpace X] : Prop where
  exists_set : ∀ (x : X) (S : ℕ → Set X), (∀ n, ConvergesTo (S n) x) →
    ∃ T ⊆ ⋃ n, S n, ConvergesTo T x ∧ ∀ n, (T ∩ S n).Infinite

end PiBase
