module

public import Mathlib

/-!
# Radial plane (S000175)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000175** — Radial plane: `ℝ²` with the finest topology making the inclusion of every
straight line (with its Euclidean topology) continuous; equivalently, `U` is open iff
`U ∩ L` is open in `L` for every line `L`. -/
@[pibase topology S000175]
structure RadialPlane where
  /-- a point of `ℝ²` -/
  val : ℝ × ℝ

instance : TopologicalSpace RadialPlane :=
  ⨆ (a : ℝ × ℝ) (v : ℝ × ℝ) (_ : v ≠ 0),
    TopologicalSpace.coinduced
      (fun t : ℝ => (⟨(a.1 + t * v.1, a.2 + t * v.2)⟩ : RadialPlane)) inferInstance

end PiBase
