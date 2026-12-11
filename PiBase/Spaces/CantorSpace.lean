module

public import Mathlib

/-!
# Cantor space $2^\omega$ (S000026)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000026** — Cantor space `2^ω`: the countable product `ℕ → Bool` with the
product topology (`Bool` discrete). -/
@[pibase topology S000026]
abbrev CantorSpace : Type := ℕ → Bool

end PiBase
