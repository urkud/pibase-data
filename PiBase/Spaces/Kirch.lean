module

public import Mathlib

/-!
# Prime integer topology (S000053)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000053** — Prime integer (Kirch) topology on `ℤ⁺`: the topology with subbasis the
arithmetic progressions `U_p(b) = b + pℤ` for `p` prime and `p ∤ b`. -/
@[pibase topology S000053]
structure Kirch where
  /-- a positive integer -/
  val : ℕ
  /-- proof the value is positive -/
  pos : 1 ≤ val

instance : TopologicalSpace Kirch :=
  generateFrom
    {S | ∃ p b : ℕ, p.Prime ∧ ¬ p ∣ b ∧ S = {x : Kirch | x.val % p = b % p}}

end PiBase
