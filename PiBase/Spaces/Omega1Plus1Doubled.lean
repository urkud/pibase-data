module

public import Mathlib
public import PiBase.Spaces.OrdinalOmega1Plus1

/-!
# $\omega_1+1$ with endpoint doubled (S000037)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000037** — `ω₁ + 1` with the endpoint doubled: `[0, ω₁]` with a second copy `ω₁'` of
its maximum (modeled by `[0,ω₁] ⊕ Unit`, `inr () = ω₁'`), where `ω₁'` has the local basis
`(β, ω₁) ∪ {ω₁'}`. -/
@[pibase topology S000037]
structure Omega1Plus1Doubled where
  /-- a point of `[0, ω₁] ⊕ {ω₁'}` -/
  val : OrdinalOmega1Plus1 ⊕ Unit

instance : TopologicalSpace Omega1Plus1Doubled :=
  generateFrom
    ({S | ∃ V : Set OrdinalOmega1Plus1, IsOpen V ∧
        S = {x : Omega1Plus1Doubled | ∃ o ∈ V, x.val = Sum.inl o}} ∪
      {S | ∃ β : Ordinal.{0}, S = {x : Omega1Plus1Doubled | x.val = Sum.inr () ∨
        ∃ o : OrdinalOmega1Plus1, x.val = Sum.inl o ∧ β < o.val ∧ o.val < ω₁}})

end PiBase
