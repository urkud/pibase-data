module

public import Mathlib
public import PiBase.Properties.CardinalityGeThree
public import PiBase.Properties.HasCutPoint
public import PiBase.Properties.HasDispersionPoint

/-!
# T000579: Has a dispersion point ∧ Cardinality $\geq 3$ ⇒ Has a cut point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a dispersion point ∧ Cardinality $\geq 3$ ⇒ Has a cut point -/
@[pibase topology T000579]
theorem hasCutPoint_of_hasDispersionPoint_of_cardinalityGeThree (X : Type*) [TopologicalSpace X]
    [HasDispersionPoint X] [CardinalityGeThree X] :
    HasCutPoint X := by
  obtain ⟨p, hp⟩ := HasDispersionPoint.exists_dispersionPoint (X := X)
  refine { exists_cutPoint := ⟨p, fun hc ↦ ?_⟩ }
  have h3 := CardinalityGeThree.le (X := X)
  have hs : ∀ a b : ({p}ᶜ : Set X), a = b := by
    have := isPreconnected_iff_preconnectedSpace.1 hc
    exact fun a b ↦ (isPreconnected_univ (α := ({p}ᶜ : Set X))).subsingleton (mem_univ a)
      (mem_univ b)
  obtain ⟨z, hz, -⟩ := Cardinal.exists_ne_ne_of_three_le h3 p p
  obtain ⟨w, hw1, hw2⟩ := Cardinal.exists_ne_ne_of_three_le h3 p z
  exact hw2 (congrArg Subtype.val (hs (⟨w, hw1⟩ : ({p}ᶜ : Set X)) ⟨z, hz⟩))

end PiBase
