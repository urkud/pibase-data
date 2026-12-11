module

public import Mathlib
public import PiBase.Spaces.LongRay

/-!
# Altered long ray (S000040)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal
open scoped Classical

/-- **S000040** — Altered long ray: `Y ∪ {∞}` where `Y` is the (open) long ray (S000038)
and each neighborhood of `∞` contains some `U_α = {∞} ∪ ((ω₁ ∖ α) × (0,1))`. -/
@[pibase topology S000040]
structure AlteredLongRay where
  /-- a point of `LongRay ⊕ {∞}` -/
  val : LongRay ⊕ Unit

instance : TopologicalSpace AlteredLongRay :=
  generateFrom
    ({S | ∃ V : Set LongRay, IsOpen V ∧ S = {x : AlteredLongRay | ∃ y ∈ V, x.val = Sum.inl y}} ∪
      {S | ∃ α : Ordinal.{0}, S = {x : AlteredLongRay | x.val = Sum.inr () ∨
        ∃ y : LongRay, x.val = Sum.inl y ∧ α ≤ (ofLex y).1.val ∧
          0 < (ofLex y).2.val ∧ (ofLex y).2.val < 1}})

end PiBase
