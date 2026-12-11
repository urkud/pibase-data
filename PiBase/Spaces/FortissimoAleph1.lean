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
structure FortissimoAleph1 where
  /-- a point of `Option [0, ω₁)` (`none` is the distinguished point `p`) -/
  val : Option OrdinalOmega1

instance : TopologicalSpace FortissimoAleph1 := fortissimoTopology (⟨none⟩ : FortissimoAleph1)

end PiBase
