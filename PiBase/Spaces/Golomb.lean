module

public import Mathlib

/-!
# Relatively prime integer topology (S000052)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000052** — Relatively prime integer (Golomb) topology on `ℤ⁺`: the topology with
basis the arithmetic progressions `U_a(b) = b + aℤ` with `gcd(a,b) = 1`. -/
@[pibase topology S000052]
structure Golomb where
  /-- a positive integer -/
  val : ℕ
  /-- proof the value is positive -/
  pos : 1 ≤ val

instance : TopologicalSpace Golomb :=
  generateFrom
    {S | ∃ a b : ℕ, 0 < a ∧ Nat.Coprime a b ∧ S = {x : Golomb | x.val % a = b % a}}

end PiBase
