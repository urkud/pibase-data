module

public import Mathlib

/-!
# Free ultrafilter topology on $\omega$ (S000145)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Filter

/-- **S000145** — Free ultrafilter topology on `ω`: for a free ultrafilter `U`, the topology
on `ω` whose open sets are `∅` together with all members of `U`. -/
@[pibase topology S000145]
structure FreeUltrafilterTopology (U : Ultrafilter ℕ) where
  /-- the underlying natural number -/
  val : ℕ

instance (U : Ultrafilter ℕ) : TopologicalSpace (FreeUltrafilterTopology U) :=
  generateFrom {S | ∃ A : Set ℕ, A ∈ U ∧ S = {x : FreeUltrafilterTopology U | x.val ∈ A}}

end PiBase
