module

public import Mathlib
public import PiBase.Properties.HasIsolatedPoint
public import PiBase.Properties.MeagerSpace

/-!
# T000314: Has an isolated point ⇒ ¬Meager
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has an isolated point ⇒ ¬Meager -/
@[pibase topology T000314]
theorem not_meagerSpace_of_hasIsolatedPoint (X : Type*) [TopologicalSpace X] [HasIsolatedPoint X] :
    ¬MeagerSpace X := by
  rintro ⟨h⟩
  obtain ⟨x, hx⟩ := HasIsolatedPoint.exists_isOpen (X := X)
  obtain ⟨S, hSo, hSd, -, hS⟩ := mem_residual_iff.1 (h.mono (subset_univ {x}))
  have : x ∈ ⋂₀ S := fun t ht ↦ by
    obtain ⟨y, rfl, hy⟩ := (hSd t ht).inter_open_nonempty {x} hx (singleton_nonempty x)
    exact hy
  exact hS this rfl

end PiBase
