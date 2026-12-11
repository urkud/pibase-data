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
abbrev ParticularPointNat := WithTopology ℕ (particularPointTopology (0 : ℕ))

end PiBase
