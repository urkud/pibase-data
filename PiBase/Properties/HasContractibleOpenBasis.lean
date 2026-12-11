module

public import PiBase.Properties.Common

/-!
# Locally contractible (P000223)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The space has a base of contractible open sets ("locally contractible" on π-Base).

This is stronger than Mathlib's `StronglyLocallyContractibleSpace` (whose contractible
neighborhoods need not be open) and than Mathlib's `LocallyContractibleSpace` (π-Base's $LC$). -/
@[pibase topology P000223]
class HasContractibleOpenBasis (X : Type*) [TopologicalSpace X] : Prop where
  isTopologicalBasis : IsTopologicalBasis {U : Set X | IsOpen U ∧ ContractibleSpace U}

end PiBase
