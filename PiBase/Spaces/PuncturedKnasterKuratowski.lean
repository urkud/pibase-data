module

public import Mathlib
public import PiBase.Spaces.KnasterKuratowski

/-!
# Punctured Knaster-Kuratowski fan (S000126)
-/

@[expose] public section

namespace PiBase

open Set

/-- **S000126** — Punctured Knaster–Kuratowski fan (Cantor's teepee): the Knaster–Kuratowski
fan (S000125) with the apex `(1/2, 1/2)` removed, with the subspace topology. -/
@[pibase topology S000126]
abbrev PuncturedKnasterKuratowski := {p : KnasterKuratowski // p.val ≠ (1 / 2, 1 / 2)}

end PiBase
