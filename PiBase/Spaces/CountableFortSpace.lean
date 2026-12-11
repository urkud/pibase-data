module

public import Mathlib

/-!
# Fort space on a countably infinite set (S000020)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000020** — Fort space on a countably infinite set:
the one-point compactification of the discrete space `ℕ`. -/
@[pibase topology S000020]
abbrev CountableFortSpace : Type := OnePoint ℕ

end PiBase
