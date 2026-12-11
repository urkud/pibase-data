module

public import Mathlib
public import PiBase.Constructors
public import PiBase.Spaces.OrdinalOmega1

/-!
# Fortissimo space of size $\aleph_1$ (S000155)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000155** — Fortissimo space of size `ℵ₁`: a set of size `ℵ₁` with a distinguished
point `p` (modeled by `none`), where every other point is isolated and the neighborhoods of
`p` are the cocountable sets containing it. -/
@[pibase topology S000155]
abbrev FortissimoAleph1 :=
  WithTopology (Option OrdinalOmega1) (fortissimoTopology (none : (Option OrdinalOmega1)))

end PiBase
