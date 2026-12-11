module

public import Mathlib
public import PiBase.Constructors

/-!
# Cocountable topology on $\mathbb R$ (S000017)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000017** — Cocountable topology on `ℝ`. -/
@[pibase topology S000017]
structure CocountableReal where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace CocountableReal := cocountableTopology CocountableReal

end PiBase
