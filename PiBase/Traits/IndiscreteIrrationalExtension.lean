module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HasCoarserSeparableMetrizableTopology
public import PiBase.Properties.LocallyMetrizableSpace
public import PiBase.Properties.SigmaRelativelyCompactSpace
public import PiBase.Properties.RothbergerSpace
public import PiBase.Properties.TotallyPathDisconnectedSpace
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.MetacompactSpace
public import PiBase.Properties.PseudocompactSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.IndiscreteIrrationalExtension
public import PiBase.Lemmas.RealExtension
public import PiBase.Lemmas.Rothberger

/-!
# Traits of `IndiscreteIrrationalExtension` (S000059)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.IndiscreteIrrationalExtension

/-- The set of irrational numbers, as a subset of `ℝ`. -/
abbrev D : Set ℝ := {x : ℝ | Irrational x}

lemma dense_D : Dense D := dense_irrational

lemma compl_D : Dᶜ = range ((↑) : ℚ → ℝ) := by
  ext x
  simp [D, Irrational]

lemma dense_Dc : Dense Dᶜ := by
  rw [compl_D]
  exact Rat.denseRange_cast

example : IndiscreteIrrationalExtension = ExtReal D := rfl

lemma not_locallyMetrizableSpace' : ¬LocallyMetrizableSpace (ExtReal D) := by
  rintro ⟨h⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q ∉ D := dense_Dc.nonempty
  obtain ⟨U, hU, hmet⟩ := h (ExtReal.mk q : ExtReal D)
  have := hmet.toPseudoMetrizableSpace
  letI := pseudoMetrizableSpacePseudoMetric U
  exact ExtReal.not_regularSpace_nhds dense_D dense_Dc (x := ExtReal.mk q) hq hU inferInstance

/-- S000059 has P000010 false. -/
@[pibase_trait]
theorem not_semiregularSpace : ¬SemiregularSpace IndiscreteIrrationalExtension := by
  exact ExtReal.not_semiregularSpace dense_D dense_Dc

/-- S000059 has P000017 false. -/
@[pibase_trait]
theorem not_sigmaCompactSpace : ¬SigmaCompactSpace IndiscreteIrrationalExtension := by
  exact ExtReal.not_sigmaCompactSpace dense_D dense_Dc

/-- S000059 has P000022 false. -/
@[pibase_trait]
theorem not_pseudocompactSpace : ¬PseudocompactSpace IndiscreteIrrationalExtension := by
  exact ExtReal.not_pseudocompactSpace (D := D)

/-- S000059 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology IndiscreteIrrationalExtension := by
  exact ExtReal.secondCountableTopology (D := D)

/-- S000059 has P000031. -/
@[pibase_trait]
theorem metacompactSpace : MetacompactSpace IndiscreteIrrationalExtension := by
  exact ExtReal.metacompactSpace (D := D)

/-- S000059 has P000036. -/
@[pibase_trait]
theorem preconnectedSpace : PreconnectedSpace IndiscreteIrrationalExtension := by
  exact ExtReal.preconnectedSpace dense_D

/-- S000059 has P000041 false. -/
@[pibase_trait]
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace IndiscreteIrrationalExtension := by
  exact ExtReal.not_locallyConnectedSpace dense_D dense_Dc

/-- S000059 has P000044 false. -/
@[pibase_trait]
theorem not_biconnectedSpace : ¬BiconnectedSpace IndiscreteIrrationalExtension := by
  exact ExtReal.not_biconnectedSpace dense_D

/-- S000059 has P000046. -/
@[pibase_trait]
theorem totallyPathDisconnectedSpace :
    TotallyPathDisconnectedSpace IndiscreteIrrationalExtension := by
  exact ExtReal.totallyPathDisconnectedSpace dense_D dense_Dc

/-- S000059 has P000068 false. -/
@[pibase_trait]
theorem not_rothbergerSpace : ¬RothbergerSpace IndiscreteIrrationalExtension := by
  exact not_rothbergerSpace_of_surjective (X := ExtReal D) ⟨ExtReal.r, ExtReal.continuous_r⟩
    ExtReal.r_surjective

/-- S000059 has P000071. -/
@[pibase_trait]
theorem sigmaRelativelyCompactSpace :
    SigmaRelativelyCompactSpace IndiscreteIrrationalExtension := by
  exact ExtReal.sigmaRelativelyCompactSpace dense_Dc (by rw [compl_D]; exact countable_range _)

/-- S000059 has P000082 false. -/
@[pibase_trait]
theorem not_locallyMetrizableSpace : ¬LocallyMetrizableSpace IndiscreteIrrationalExtension := by
  exact not_locallyMetrizableSpace'

/-- S000059 has P000166. -/
@[pibase_trait]
theorem hasCoarserSeparableMetrizableTopology :
    HasCoarserSeparableMetrizableTopology IndiscreteIrrationalExtension := by
  exact ExtReal.hasCoarserSeparableMetrizableTopology (D := D)

end PiBase.IndiscreteIrrationalExtension
