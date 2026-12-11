module

public import Mathlib
public import PiBase.Constructors

/-!
# Fortissimo space on $\mathbb R$ (S000022)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000022** — Fortissimo space on `ℝ`: every point other than `0` is isolated
and neighborhoods of `0` are the cocountable sets containing `0`. -/
@[pibase topology S000022]
structure FortissimoReal where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace FortissimoReal := fortissimoTopology (⟨0⟩ : FortissimoReal)

end PiBase
