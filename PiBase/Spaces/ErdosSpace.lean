module

public import Mathlib
public import PiBase.Spaces.Common.IsRatReal

/-!
# Erdős space (S000142)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000142** — Erdős space: the subspace of `ℓ²` consisting of the sequences all of whose
entries are rational. -/
@[pibase topology S000142]
abbrev ErdosSpace := {x : lp (fun _ : ℕ => ℝ) 2 // ∀ i, IsRatReal (x i)}

end PiBase
