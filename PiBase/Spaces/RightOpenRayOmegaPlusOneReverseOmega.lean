module

public import Mathlib

/-!
# Right "open-ray" topology on $\omega+1+\omega^\ast$ (S000167)
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace Ordinal

/-- **S000167** — Right "open-ray" topology on `(ω + 1) + ω*`: the open sets are `X` and the
rays `(a, →)`, where `ω*` is `ω` with the reverse order. -/
@[pibase topology S000167]
abbrev RightOpenRayOmegaPlusOneReverseOmega := WithTopology (Lex (WithTop ℕ ⊕ ℕᵒᵈ)) <|
  generateFrom {S | ∃ a : Lex (WithTop ℕ ⊕ ℕᵒᵈ),
    S = {x : (Lex (WithTop ℕ ⊕ ℕᵒᵈ)) | a < x}}

end PiBase
