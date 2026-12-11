module

public import Mathlib
public import PiBase.Spaces.Common.IsRatReal
public import PiBase.Spaces.NiemytzkiPlane

/-!
# Rational tangent disc topology (S000075)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000075** — Rational tangent disc topology: the subspace of the Niemytzki plane
(S000074) consisting of the open upper half-plane together with the rational points of the
`x`-axis. -/
@[pibase topology S000075]
abbrev RationalTangentDisc :=
  {p : NiemytzkiPlane // 0 < p.ofTopology.val.2 ∨ (p.ofTopology.val.2 = 0 ∧ IsRatReal p.ofTopology.val.1)}

end PiBase
