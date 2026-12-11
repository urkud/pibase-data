module

public import PiBase.Properties.Common

/-!
# Semilocally contractible (P000239)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every point has a neighborhood whose inclusion into `X` is null-homotopic. -/
@[pibase topology P000239]
class SemilocallyContractibleSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_nhds : ∀ x : X, ∃ U ∈ 𝓝 x,
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X)).Nullhomotopic

end PiBase
