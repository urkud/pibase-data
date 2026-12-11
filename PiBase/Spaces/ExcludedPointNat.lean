module

public import Mathlib
public import PiBase.Constructors

/-!
# Excluded Point Topology on a Countably Infinite Set (S000012)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000012** — Excluded point topology on a countably infinite set (`p = 0`). -/
@[pibase topology S000012]
structure ExcludedPointNat where
  /-- the underlying natural number -/
  val : ℕ

instance : TopologicalSpace ExcludedPointNat := excludedPointTopology (⟨0⟩ : ExcludedPointNat)

end PiBase
