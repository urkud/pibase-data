module

public import Mathlib

/-!
# Ellentuck topology on $[\omega]^\omega$ (S000223)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace
open scoped Classical

/-- The underlying set of `Ellentuck`. -/
abbrev Ellentuck.Carrier := {x : Set ℕ // x.Infinite}

/-- **S000223** — Ellentuck topology on `[ω]^ω` (the infinite subsets of `ω`): the topology
with basis the sets `[s, A] = {B : s ⊆ B ⊆ s ∪ A and max(s) < min(B ∖ s)}` for `s ⊆ ω`
finite and `A ⊆ ω` infinite. -/
@[pibase topology S000223]
abbrev Ellentuck := WithTopology Ellentuck.Carrier <|
  generateFrom
    {S | ∃ (s : Finset ℕ) (A : Set ℕ),
      S = {B : Ellentuck.Carrier | (↑s ⊆ B.val) ∧ (B.val ⊆ ↑s ∪ A) ∧
        (∀ b ∈ B.val, b ∉ s → ∀ m ∈ s, m < b)}}

end PiBase
