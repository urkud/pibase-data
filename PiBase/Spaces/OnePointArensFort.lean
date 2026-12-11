module

public import Mathlib
public import PiBase.Spaces.ArensFort

/-!
# One-point compactification of the Arens-Fort space (S000165)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000165** — One-point compactification of the Arens-Fort space (S000023). -/
@[pibase topology S000165]
abbrev OnePointArensFort := OnePoint ArensFort

end PiBase
