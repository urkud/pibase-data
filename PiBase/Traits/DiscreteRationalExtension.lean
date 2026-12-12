module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.StronglyChoquetSpace
public import PiBase.Properties.HasIsolatedPoint
public import PiBase.Properties.MengerSpace
public import PiBase.Properties.CardinalityEqContinuum
public import PiBase.Properties.ZeroDimensionalSpace
public import PiBase.Spaces.DiscreteRationalExtension
public import PiBase.Lemmas.RealDiscreteExtension

/-!
# Traits of `DiscreteRationalExtension` (S000062)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DiscreteRationalExtension
/-- The set of rationals. -/
abbrev D : Set ℝ := {x : ℝ | IsRatReal x}

lemma countable_D : D.Countable :=
  Set.Countable.mono (by rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩) (countable_range ((↑) : ℚ → ℝ))

lemma dense_D : Dense D := Rat.denseRange_cast

example : DiscreteRationalExtension = DiscExtReal D := rfl


/-- S000062 has P000003. -/
@[pibase_trait]
theorem t2Space : T2Space DiscreteRationalExtension := by
  exact inferInstanceAs (T2Space (DiscExtReal D))

/-- S000062 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology DiscreteRationalExtension := by
  exact DiscExtReal.secondCountableTopology countable_D

/-- S000062 has P000050. -/
@[pibase_trait]
theorem zeroDimensionalSpace : ZeroDimensionalSpace DiscreteRationalExtension := by
  exact ⟨DiscExtReal.isTopologicalBasis_clopen dense_D⟩

/-- S000062 has P000065. -/
@[pibase_trait]
theorem cardinalityEqContinuum : CardinalityEqContinuum DiscreteRationalExtension := by
  exact (⟨DiscExtReal.mk_eq⟩ : CardinalityEqContinuum (DiscExtReal D))

/-- S000062 has P000139. -/
@[pibase_trait]
theorem hasIsolatedPoint : HasIsolatedPoint DiscreteRationalExtension := by
  exact (⟨DiscExtReal.mk 0, DiscExtReal.isOpen_singleton (D := D)
    (show IsRatReal 0 from ⟨0, by simp⟩)⟩ : HasIsolatedPoint (DiscExtReal D))

/-- S000062 has P000206. -/
@[pibase_trait]
theorem stronglyChoquetSpace : StronglyChoquetSpace DiscreteRationalExtension := by
  exact DiscExtReal.stronglyChoquetSpace (D := D)

end PiBase.DiscreteRationalExtension
