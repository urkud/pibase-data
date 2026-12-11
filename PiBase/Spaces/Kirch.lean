module

public import Mathlib

/-!
# Prime integer topology (S000053)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- The underlying set of `Kirch`. -/
abbrev Kirch.Carrier := {x : ℕ // 1 ≤ x}

/-- **S000053** — Prime integer (Kirch) topology on `ℤ⁺`: the topology with subbasis the
arithmetic progressions `U_p(b) = b + pℤ` for `p` prime and `p ∤ b`. -/
@[pibase topology S000053]
abbrev Kirch := WithTopology Kirch.Carrier <|
  generateFrom
    {S | ∃ p b : ℕ, p.Prime ∧ ¬ p ∣ b ∧ S = {x : Kirch.Carrier | x.val % p = b % p}}

end PiBase
