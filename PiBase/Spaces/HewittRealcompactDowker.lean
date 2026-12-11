module

public import Mathlib
public import PiBase.Spaces.Common.BoxProductOmegaPlus

/-!
# Hewitt realcompactification of Rudin's Dowker space (S000208)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000208** — Hewitt realcompactification of Rudin's Dowker space: the subspace of the
box product `∏ₙ (ω_{n+1}+1)` consisting of the functions `f` such that `ω < cf(f(n))` for
all `n`. -/
@[pibase topology S000208]
abbrev HewittRealcompactDowker :=
  {f : BoxProductOmegaPlus // ∀ n, Cardinal.aleph0 < (f.ofTopology n).val.cof}

end PiBase
