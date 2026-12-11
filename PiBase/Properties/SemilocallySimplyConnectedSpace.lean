module

public import PiBase.Properties.Common

/-!
# Semilocally simply connected (P000229)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every point `x` has a neighborhood `U` such that every loop at `x` in `U` is null-homotopic
in `X`. -/
@[pibase topology P000229]
class SemilocallySimplyConnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_nhds : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x)

end PiBase
