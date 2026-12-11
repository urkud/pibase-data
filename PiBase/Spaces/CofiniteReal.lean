module

public import Mathlib
public import PiBase.Constructors

/-!
# Cofinite topology on $\mathbb R$ (S000016)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000016** — Cofinite topology on `ℝ`. -/
@[pibase topology S000016]
structure CofiniteReal where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace CofiniteReal := cofiniteTopology CofiniteReal

end PiBase
