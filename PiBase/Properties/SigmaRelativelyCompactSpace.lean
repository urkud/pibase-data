module

public import PiBase.Properties.Common

/-!
# $\sigma$-relatively-compact (P000071)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- `X` is a countable union of sets that are relatively compact to `X`: every open cover of `X`
has a finite subfamily covering the set. -/
@[pibase topology P000071]
class SigmaRelativelyCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_seq : ∃ R : ℕ → Set X, ⋃ n, R n = univ ∧ ∀ n, ∀ 𝒰 : Set (Set X), IsOpenSetCover 𝒰 →
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ R n ⊆ ⋃₀ 𝒱

end PiBase
