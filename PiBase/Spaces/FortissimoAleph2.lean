module

public import Mathlib
public import PiBase.Constructors

/-!
# Fortissimo space of size $\aleph_2$ (S000157)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000157** — Fortissimo space of size `ℵ₂`: a set of size `ℵ₂` with a distinguished
point `p` (modeled by `none`), as in S000155. -/
@[pibase topology S000157]
structure FortissimoAleph2 where
  /-- a point of `Option [0, ω₂)` (`none` is the distinguished point `p`) -/
  val : Option {o : Ordinal.{0} // o < ω_ 2}

instance : TopologicalSpace FortissimoAleph2 := fortissimoTopology (⟨none⟩ : FortissimoAleph2)

end PiBase
