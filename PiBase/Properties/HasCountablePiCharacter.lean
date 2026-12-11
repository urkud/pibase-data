module

public import PiBase.Properties.Common

/-!
# Has countable $\pi$-character (P000244)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Every point has a countable local π-base: a countable family of nonempty open sets such that
every neighborhood of the point contains one of them. -/
@[pibase topology P000244]
class HasCountablePiCharacter (X : Type*) [TopologicalSpace X] : Prop where
  exists_piBase : ∀ x : X, ∃ 𝒱 : Set (Set X), 𝒱.Countable ∧ (∀ V ∈ 𝒱, IsOpen V ∧ V.Nonempty) ∧
    ∀ U ∈ 𝓝 x, ∃ V ∈ 𝒱, V ⊆ U

end PiBase
