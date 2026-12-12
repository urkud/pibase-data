module

public import Mathlib
public import PiBase.Properties.CardinalityGeThree
public import PiBase.Properties.HasCutPoint

/-!
# T000558: Has a cut point ⇒ Cardinality $\geq 3$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a cut point ⇒ Cardinality $\geq 3$ -/
@[pibase topology T000558]
theorem cardinalityGeThree_of_hasCutPoint (X : Type*) [TopologicalSpace X] [HasCutPoint X] :
    CardinalityGeThree X := by
  obtain ⟨p, hp⟩ := HasCutPoint.exists_cutPoint (X := X)
  have hns : ¬ ({p}ᶜ : Set X).Subsingleton := fun h => hp h.isPreconnected
  simp only [Set.Subsingleton, not_forall] at hns
  obtain ⟨a, ha, b, hb, h3⟩ := hns
  have h1 : a ≠ p := ha
  have h2 : b ≠ p := hb
  refine ⟨?_⟩
  rw [Cardinal.le_mk_iff_exists_set]
  refine ⟨{p, a, b}, ?_⟩
  rw [Cardinal.mk_insert (by simp [Ne.symm h1, Ne.symm h2]),
    Cardinal.mk_insert (by simpa using h3)]
  simp
  norm_num

end PiBase
