module

public import Mathlib

/-!
# Appert space (S000096)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal
open scoped Classical

/-- A set of natural numbers has natural density `1`. -/
def HasDensityOne (A : Set ℕ) : Prop :=
  Filter.Tendsto (fun n => (((Finset.range n).filter (· ∈ A)).card : ℝ) / n) Filter.atTop (nhds 1)

/-- **S000096** — Appert space on the positive integers: `U` is open iff `1 ∉ U`, or `1 ∈ U`
and `U` has natural density `1`. -/
@[pibase topology S000096]
structure AppertSpace where
  /-- a positive integer -/
  val : ℕ

instance : TopologicalSpace AppertSpace :=
  generateFrom
    ({S | ∃ n : ℕ, n ≠ 1 ∧ S = {x : AppertSpace | x.val = n}} ∪
      {S | ∃ A : Set ℕ, 1 ∈ A ∧ HasDensityOne A ∧ S = {x : AppertSpace | x.val ∈ A}})

end PiBase
