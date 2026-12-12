module

public import Mathlib
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.HasCofiniteTopology
public import PiBase.Lemmas.Cofinite

/-!
# T000796: Has a cofinite topology ∧ Has multiple points ⇒ ¬Fixed point property
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a cofinite topology ∧ Has multiple points ⇒ ¬Fixed point property -/
@[pibase topology T000796]
theorem not_fixedPointProperty_of_hasCofiniteTopology_of_nontrivial (X : Type*)
    [TopologicalSpace X] [HasCofiniteTopology X] [Nontrivial X] :
    ¬FixedPointProperty X := by
  obtain ⟨σ, hσ⟩ := exists_perm_forall_ne X
  intro hfix
  have hc : Continuous σ :=
    HasCofiniteTopology.continuous_of_finite_preimage fun s hs =>
      hs.preimage σ.injective.injOn
  obtain ⟨x, hx⟩ := hfix.exists_fixed ⟨σ, hc⟩
  exact hσ x hx

end PiBase
