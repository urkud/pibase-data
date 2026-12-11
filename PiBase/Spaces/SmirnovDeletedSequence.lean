module

public import Mathlib

/-!
# Smirnov's deleted sequence topology (S000056)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000056** — Smirnov's deleted sequence topology on `ℝ`: open sets are `U ∖ B` where
`U` is Euclidean open and `B ⊆ K = {1/n : n ≥ 1}`. -/
@[pibase topology S000056]
structure SmirnovDeletedSequence where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace SmirnovDeletedSequence :=
  generateFrom
    {S | ∃ (U B : Set ℝ), IsOpen U ∧ (B ⊆ {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n}) ∧
      S = {x : SmirnovDeletedSequence | x.val ∈ U ∧ x.val ∉ B}}

end PiBase
