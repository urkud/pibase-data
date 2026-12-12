module

public import Mathlib

/-!
# Countable sum of Sierpinski spaces (S000047)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000047** — Countable sum of Sierpiński spaces (Hjalmar Ekdal topology) on `ℕ`
(π-Base uses the positive integers; we shift by one): `U` is open iff for every even `p ∈ U` we
also have `p+1 ∈ U`.
Equivalently, the topological sum of countably many Sierpiński spaces. -/
@[pibase topology S000047]
abbrev HjalmarEkdal := WithTopology ℕ <|
  generateFrom
    {S | ∃ n : ℕ, S = {x : ℕ | x = n ∨ (Even n ∧ x = n + 1)}}

end PiBase
