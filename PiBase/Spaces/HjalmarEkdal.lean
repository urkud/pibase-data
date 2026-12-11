module

public import Mathlib

/-!
# Countable sum of Sierpinski spaces (S000047)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000047** — Countable sum of Sierpiński spaces (Hjalmar Ekdal topology) on the
positive integers: `U` is open iff for every odd `p ∈ U` we also have `p+1 ∈ U`.
Equivalently, the topological sum of countably many Sierpiński spaces. -/
@[pibase topology S000047]
structure HjalmarEkdal where
  /-- the underlying natural number (modeling a positive integer) -/
  val : ℕ

instance : TopologicalSpace HjalmarEkdal :=
  generateFrom
    {S | ∃ n : ℕ, S = {x : HjalmarEkdal | x.val = n ∨ (Odd n ∧ x.val = n + 1)}}

end PiBase
