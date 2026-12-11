module

public import Mathlib

/-!
# Countable complement extension topology on the real numbers (S000055)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000055** — Countable complement extension topology on `ℝ`: the join of the Euclidean
topology (S000025) and the cocountable topology (S000017). -/
@[pibase topology S000055]
structure CountableComplementExtension where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace CountableComplementExtension :=
  generateFrom
    {S | ∃ V : Set ℝ, (IsOpen V ∨ Vᶜ.Countable) ∧ S = {x : CountableComplementExtension | x.val ∈ V}}

end PiBase
