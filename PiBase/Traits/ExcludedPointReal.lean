module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.CardinalityEqContinuum
public import PiBase.Properties.CountableChainCondition
public import PiBase.Spaces.ExcludedPointReal
public import PiBase.Lemmas.ExcludedPoint

/-!
# Traits of `ExcludedPointReal` (S000013)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.ExcludedPointReal

/-- S000013 has P000029 false. -/
@[pibase_trait]
theorem not_countableChainCondition : ¬CountableChainCondition ExcludedPointReal := by
  rintro ⟨h⟩
  set e := WithTopology.toTopology (excludedPointTopology (0 : ℝ))
  have hc := h ((fun x ↦ {e x}) '' {0}ᶜ) (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨ExcludedPoint.isOpen_singleton fun h ↦ hx (WithTopology.toTopology_injective _ h),
      singleton_nonempty _⟩) (by
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    exact disjoint_singleton.2 fun h ↦ hne (congrArg (fun z ↦ ({z} : Set _)) h))
  have hinj : InjOn (fun x ↦ ({e x} : Set ExcludedPointReal)) {0}ᶜ := fun x _ y _ hxy ↦
    WithTopology.toTopology_injective _ (singleton_injective hxy)
  exact Cardinal.not_countable_real ((countable_of_injective_of_countable_image hinj hc).union
    (countable_singleton 0) |>.mono (by simp))

/-- S000013 has P000065. -/
@[pibase_trait]
theorem cardinalityEqContinuum : CardinalityEqContinuum ExcludedPointReal :=
  ⟨by rw [Cardinal.mk_congr (WithTopology.equiv ℝ _), Cardinal.mk_real]⟩

/-- S000013 has P000089. -/
@[pibase_trait]
theorem fixedPointProperty : FixedPointProperty ExcludedPointReal :=
  ExcludedPoint.fixedPointProperty

/-- S000013 has P000090. -/
@[pibase_trait]
theorem alexandrovDiscrete : AlexandrovDiscrete ExcludedPointReal :=
  ExcludedPoint.alexandrovDiscrete

/-- S000013 has P000203. -/
@[pibase_trait]
theorem almostDiscreteSpace : AlmostDiscreteSpace ExcludedPointReal :=
  ExcludedPoint.almostDiscreteSpace

end PiBase.ExcludedPointReal
