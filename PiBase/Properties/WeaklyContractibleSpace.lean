module

public import PiBase.Properties.Common

/-!
# Weakly contractible (P000242)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- `X` is nonempty and every map from a sphere to `X` is null-homotopic. -/
@[pibase topology P000242]
class WeaklyContractibleSpace (X : Type*) [TopologicalSpace X] : Prop where
  nonempty : Nonempty X
  nullhomotopic : ∀ (n : ℕ) (f : C(Sphere n, X)), f.Nullhomotopic

end PiBase
