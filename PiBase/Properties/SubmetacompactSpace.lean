module

public import PiBase.Properties.Common

/-!
# Submetacompact (P000194)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every open cover `𝒰` has a $θ$-sequence of open refinements: open covers `𝒱 n` refining `𝒰`
such that each point is in finitely many members of some `𝒱 n`. -/
@[pibase topology P000194]
class SubmetacompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_seq : ∀ 𝒰 : Set (Set X), IsOpenSetCover 𝒰 →
    ∃ 𝒱 : ℕ → Set (Set X), (∀ n, IsOpenSetCover (𝒱 n) ∧ Refines (𝒱 n) 𝒰) ∧
      ∀ x, ∃ n, {V ∈ 𝒱 n | x ∈ V}.Finite

end PiBase
