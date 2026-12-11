module

public import Mathlib
public import PiBase.Constructors

/-!
# Particular point topology on a countably infinite set (S000008)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000008** — Particular point topology on a countably infinite set (`p = 0`). -/
@[pibase topology S000008]
structure ParticularPointNat where
  /-- the underlying natural number -/
  val : ℕ

instance : TopologicalSpace ParticularPointNat := particularPointTopology (⟨0⟩ : ParticularPointNat)

end PiBase
