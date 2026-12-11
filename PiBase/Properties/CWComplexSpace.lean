module

public import PiBase.Properties.Common

/-!
# CW complex (P000240)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- `X` admits the structure of a CW complex. CW complexes are Hausdorff; Mathlib's
`Topology.CWComplex` is meant to be used in Hausdorff spaces, so we require this explicitly. -/
@[pibase topology P000240]
class CWComplexSpace (X : Type*) [TopologicalSpace X] : Prop extends T2Space X where
  nonempty_cwComplex : Nonempty (Topology.CWComplex (univ : Set X))

end PiBase
