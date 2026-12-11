module

public import Mathlib
public import PiBase.Spaces.SequentialFan

/-!
# One-point compactification of the sequential fan $S_\omega$ (S000097)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000097** — One-point compactification of the sequential fan `S_ω` (S000131). -/
@[pibase topology S000097]
abbrev OnePointSequentialFan := OnePoint SequentialFan

end PiBase
