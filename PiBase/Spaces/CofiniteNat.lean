module

public import Mathlib
public import PiBase.Constructors

/-!
# Cofinite topology on $\omega$ (S000015)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000015** — Cofinite topology on `ω`. -/
@[pibase topology S000015]
structure CofiniteNat where
  /-- the underlying natural number -/
  val : ℕ

instance : TopologicalSpace CofiniteNat := cofiniteTopology CofiniteNat

end PiBase
