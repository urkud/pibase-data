module

public import Mathlib
public import PiBase.Properties.HasCofiniteTopology

/-!
# T000795: Has a cofinite topology ⇒ Noetherian
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a cofinite topology ⇒ Noetherian -/
@[pibase topology T000795]
theorem noetherianSpace_of_hasCofiniteTopology (X : Type*) [TopologicalSpace X]
    [HasCofiniteTopology X] :
    TopologicalSpace.NoetherianSpace X := by
  have h := HasCofiniteTopology.eq_cofinite (X := X)
  refine noetherianSpace_of_surjective (α := CofiniteTopology X) WithTopology.ofTopology ?_
    (WithTopology.ofTopology_surjective _)
  rw [h]
  exact WithTopology.continuous_ofTopology _

end PiBase
