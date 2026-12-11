module

public import Mathlib

/-!
# Relatively prime integer topology (S000052)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- The underlying set of `Golomb`. -/
abbrev Golomb.Carrier := {x : ℕ // 1 ≤ x}

/-- **S000052** — Relatively prime integer (Golomb) topology on `ℤ⁺`: the topology with
basis the arithmetic progressions `U_a(b) = b + aℤ` with `gcd(a,b) = 1`. -/
@[pibase topology S000052]
abbrev Golomb := WithTopology Golomb.Carrier <|
  generateFrom
    {S | ∃ a b : ℕ, 0 < a ∧ Nat.Coprime a b ∧ S = {x : Golomb.Carrier | x.val % a = b % a}}

end PiBase
