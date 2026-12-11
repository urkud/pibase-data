module

public import PiBase.Properties.Common

/-!
# Hemicompact (P000111)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- There are compact sets `K n` such that every compact set is contained in some `K n`. -/
@[pibase topology P000111]
class HemicompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_seq : ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ ∀ C, IsCompact C → ∃ n, C ⊆ K n

end PiBase
