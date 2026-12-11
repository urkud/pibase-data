module

public import Mathlib

/-!
# Poset $\{-1,0_a,0_b\}\cup\{1/n\}_{n=1}^\infty$ with Alexandrov topology (S000152)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000152** — The poset `{-1, 0_a, 0_b} ∪ {1/n}_{n≥1}` (modeled by `Option (Bool ⊕ ℕ)`,
with `none = -1`, `inl false = 0_a`, `inl true = 0_b`, `inr k = 1/(k+1)`) with the Alexandrov
topology: `-1` is below everything, `0_a` and `0_b` are incomparable and below every `1/n`,
and the `1/n` have their usual order. The open sets are the upper sets. -/
@[pibase topology S000152]
structure PosetMinusOne where
  /-- a point of `{-1, 0_a, 0_b} ∪ {1/n}` -/
  val : Option (Bool ⊕ ℕ)

instance : TopologicalSpace PosetMinusOne :=
  generateFrom
    ({{x : PosetMinusOne | x.val = some (Sum.inl false) ∨ ∃ k : ℕ, x.val = some (Sum.inr k)}} ∪
      {{x : PosetMinusOne | x.val = some (Sum.inl true) ∨ ∃ k : ℕ, x.val = some (Sum.inr k)}} ∪
      {S | ∃ n : ℕ, S = {x : PosetMinusOne | ∃ m : ℕ, m ≤ n ∧ x.val = some (Sum.inr m)}})

end PiBase
