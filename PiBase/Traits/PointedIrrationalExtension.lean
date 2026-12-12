module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.StronglyChoquetSpace
public import PiBase.Properties.CutPointSpace
public import PiBase.Properties.HasCoarserSeparableMetrizableTopology
public import PiBase.Properties.LocallyOrderableSpace
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.HomogeneousSpace
public import PiBase.Properties.SigmaRelativelyCompactSpace
public import PiBase.Properties.RothbergerSpace
public import PiBase.Properties.TotallyPathDisconnectedSpace
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.CountablyMetacompactSpace
public import PiBase.Properties.PseudocompactSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.PointedIrrationalExtension
public import PiBase.Lemmas.PointedExtension
public import PiBase.Lemmas.PointedHomogeneous
public import PiBase.Lemmas.PointedExtension1
public import PiBase.Lemmas.PointedExtension2
public import PiBase.Lemmas.Rothberger
public import PiBase.Lemmas.PointedIrrational

/-!
# Traits of `PointedIrrationalExtension` (S000061)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.PointedIrrationalExtension

/-- The set of irrational numbers, as a subset of `ℝ`. -/
abbrev D : Set ℝ := {x : ℝ | Irrational x}

example : PointedIrrationalExtension = PtReal D := rfl

lemma dense_D : Dense D := dense_irrational

lemma compl_D : Dᶜ = range ((↑) : ℚ → ℝ) := by
  ext x
  simp [D, Irrational]

lemma dense_Dc : Dense Dᶜ := by
  rw [compl_D]
  exact Rat.denseRange_cast

lemma countable_Dc : Dᶜ.Countable := by
  rw [compl_D]
  exact countable_range _

/-- S000061 has P000010 false. -/
@[pibase_trait]
theorem not_semiregularSpace : ¬SemiregularSpace PointedIrrationalExtension := by
  exact PtReal.not_semiregularSpace dense_D dense_Dc

/-- S000061 has P000022 false. -/
@[pibase_trait]
theorem not_pseudocompactSpace : ¬PseudocompactSpace PointedIrrationalExtension := by
  exact PtReal.not_pseudocompactSpace (D := D)

/-- S000061 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology PointedIrrationalExtension := by
  exact PtReal.secondCountableTopology

/-- S000061 has P000033 false. -/
@[pibase_trait]
theorem not_countablyMetacompactSpace :
    ¬CountablyMetacompactSpace PointedIrrationalExtension := by
  exact PtReal.not_countablyMetacompactSpace

/-- S000061 has P000044 false. -/
@[pibase_trait]
theorem not_biconnectedSpace : ¬BiconnectedSpace PointedIrrationalExtension := by
  exact PtReal.not_biconnectedSpace dense_D

/-- S000061 has P000046. -/
@[pibase_trait]
theorem totallyPathDisconnectedSpace :
    TotallyPathDisconnectedSpace PointedIrrationalExtension := by
  exact PtReal.totallyPathDisconnectedSpace dense_D dense_Dc

/-- S000061 has P000068 false. -/
@[pibase_trait]
theorem not_rothbergerSpace : ¬RothbergerSpace PointedIrrationalExtension := by
  exact not_rothbergerSpace_of_surjective ⟨PtReal.r (D := D), PtReal.continuous_r⟩
    (PtReal.r_surjective (D := D))

/-- S000061 has P000071. -/
@[pibase_trait]
theorem sigmaRelativelyCompactSpace : SigmaRelativelyCompactSpace PointedIrrationalExtension := by
  exact PtReal.sigmaRelativelyCompactSpace dense_Dc countable_Dc

/-- S000061 has P000086. -/
@[pibase_trait]
theorem homogeneousSpace : HomogeneousSpace PointedIrrationalExtension := by
  exact ⟨fun p p' ↦ PtReal.homogeneousSpace_of (D := D) exists_homeo_irr_finite p p'⟩

/-- S000061 has P000089 false. -/
@[pibase_trait]
theorem not_fixedPointProperty : ¬FixedPointProperty PointedIrrationalExtension := by
  exact PtReal.not_fixedPointProperty (D := D) (fun x hx ↦ by simpa using hx.add_ratCast 1)

/-- S000061 has P000120. -/
@[pibase_trait]
theorem locallyOrderableSpace : LocallyOrderableSpace PointedIrrationalExtension := by
  exact PtReal.locallyOrderableSpace

/-- S000061 has P000166. -/
@[pibase_trait]
theorem hasCoarserSeparableMetrizableTopology :
    HasCoarserSeparableMetrizableTopology PointedIrrationalExtension := by
  exact PtReal.hasCoarserSeparableMetrizableTopology (D := D)

/-- S000061 has P000205. -/
@[pibase_trait]
theorem cutPointSpace : CutPointSpace PointedIrrationalExtension := by
  exact PtReal.cutPointSpace dense_D

/-- S000061 has P000206. -/
@[pibase_trait]
theorem stronglyChoquetSpace : StronglyChoquetSpace PointedIrrationalExtension := by
  exact PtReal.stronglyChoquetSpace

end PiBase.PointedIrrationalExtension
