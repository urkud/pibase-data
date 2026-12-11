module

public import Mathlib
public import PiBase.Spaces.OrdinalOmega1Plus1

/-!
# Countable $\sigma$-product $\sigma(\omega_1+1)^\omega$ (S000181)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000181** — Countable `σ`-product `σ(ω₁+1)^ω`: the subspace of `(ω₁+1)^ω` consisting
of the functions with finite support (nonzero on only finitely many inputs). -/
@[pibase topology S000181]
abbrev SigmaProductOmega1 :=
  {f : ℕ → OrdinalOmega1Plus1 // {n | (f n).val ≠ 0}.Finite}

end PiBase
