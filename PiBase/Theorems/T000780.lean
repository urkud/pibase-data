module

public import Mathlib
public import PiBase.Properties.HasCofiniteTopology
public import PiBase.Properties.HomogeneousSpace
public import PiBase.Lemmas.Cofinite

/-!
# T000780: Has a cofinite topology ⇒ Homogeneous
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a cofinite topology ⇒ Homogeneous -/
@[pibase topology T000780]
theorem homogeneousSpace_of_hasCofiniteTopology (X : Type*) [TopologicalSpace X]
    [HasCofiniteTopology X] :
    HomogeneousSpace X := by
  classical
  refine ⟨fun a b => ?_⟩
  have hc : Continuous (Equiv.swap a b) :=
    HasCofiniteTopology.continuous_of_finite_preimage fun s hs =>
      hs.preimage (Equiv.injective _).injOn
  refine ⟨Homeomorph.mk (Equiv.swap a b) hc (by simpa using hc), ?_⟩
  simp

end PiBase
