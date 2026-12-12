module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HasClosedDiscreteSubsetOfSizeContinuum
public import PiBase.Properties.CutPointSpace
public import PiBase.Properties.SigmaConnectedSpace
public import PiBase.Properties.HasCoarserSeparableMetrizableTopology
public import PiBase.Properties.HasSigmaLocallyFiniteKNetwork
public import PiBase.Properties.DevelopableSpace
public import PiBase.Properties.LocallyCountableSpace
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.HomogeneousSpace
public import PiBase.Properties.LocallyMetrizableSpace
public import PiBase.Properties.MeagerSpace
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.PseudocompactSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.PointedRationalExtension
public import PiBase.Lemmas.PointedExtension
public import PiBase.Lemmas.PointedHomogeneous
public import PiBase.Lemmas.PointedExtension1
public import PiBase.Lemmas.PointedExtension2
public import PiBase.Lemmas.PointedExtension3
public import PiBase.Lemmas.PointedExtension4

/-!
# Traits of `PointedRationalExtension` (S000060)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.PointedRationalExtension

/-- The set of rational numbers, as a subset of `ℝ`. -/
abbrev D : Set ℝ := {x : ℝ | IsRatReal x}

example : PointedRationalExtension = PtReal D := rfl

lemma dense_D : Dense D := Rat.denseRange_cast

lemma dense_Dc : Dense Dᶜ := by
  have : Dᶜ = {x : ℝ | Irrational x} := by
    ext x
    simp [D, IsRatReal, Irrational]
  rw [this]
  exact dense_irrational

lemma countable_D : D.Countable := countable_range _

/-- An enumeration of the rationals. -/
noncomputable def enum : ℕ → ℝ := fun n ↦ (((Denumerable.eqv ℚ).symm n : ℚ) : ℝ)

lemma enum_injective : Function.Injective enum := fun _ _ h ↦
  (Denumerable.eqv ℚ).symm.injective (Rat.cast_injective h)

lemma range_enum : range enum = D := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨Denumerable.eqv ℚ q, by simp [enum]⟩

/-- S000060 has P000010 false. -/
@[pibase_trait]
theorem not_semiregularSpace : ¬SemiregularSpace PointedRationalExtension := by
  exact PtReal.not_semiregularSpace dense_D dense_Dc

/-- S000060 has P000022 false. -/
@[pibase_trait]
theorem not_pseudocompactSpace : ¬PseudocompactSpace PointedRationalExtension := by
  exact PtReal.not_pseudocompactSpace (D := D)

/-- S000060 has P000026. -/
@[pibase_trait]
theorem separableSpace : TopologicalSpace.SeparableSpace PointedRationalExtension := by
  exact PtReal.separableSpace dense_D countable_D

/-- S000060 has P000044 false. -/
@[pibase_trait]
theorem not_biconnectedSpace : ¬BiconnectedSpace PointedRationalExtension := by
  exact PtReal.not_biconnectedSpace dense_D

/-- S000060 has P000056. -/
@[pibase_trait]
theorem meagerSpace : MeagerSpace PointedRationalExtension := by
  exact PtReal.meagerSpace dense_D countable_D

/-- S000060 has P000082. -/
@[pibase_trait]
theorem locallyMetrizableSpace : LocallyMetrizableSpace PointedRationalExtension := by
  exact PtReal.locallyMetrizableSpace (D := D)

/-- S000060 has P000086. -/
@[pibase_trait]
theorem homogeneousSpace : HomogeneousSpace PointedRationalExtension := by
  exact ⟨fun p p' ↦ PtReal.homogeneousSpace_of (D := D) exists_homeo_rat_finite p p'⟩

/-- S000060 has P000089 false. -/
@[pibase_trait]
theorem not_fixedPointProperty : ¬FixedPointProperty PointedRationalExtension := by
  exact PtReal.not_fixedPointProperty (D := D)
    (by rintro x ⟨q, rfl⟩; exact ⟨q + 1, by push_cast; rfl⟩)

/-- S000060 has P000093. -/
@[pibase_trait]
theorem locallyCountableSpace : LocallyCountableSpace PointedRationalExtension := by
  exact PtReal.locallyCountableSpace countable_D

/-- S000060 has P000110. -/
@[pibase_trait]
theorem developableSpace : DevelopableSpace PointedRationalExtension := by
  exact PtReal.developableSpace enum range_enum

/-- S000060 has P000118. -/
@[pibase_trait]
theorem hasSigmaLocallyFiniteKNetwork :
    HasSigmaLocallyFiniteKNetwork PointedRationalExtension := by
  exact PtReal.hasSigmaLocallyFiniteKNetwork (D := D)

/-- S000060 has P000166. -/
@[pibase_trait]
theorem hasCoarserSeparableMetrizableTopology :
    HasCoarserSeparableMetrizableTopology PointedRationalExtension := by
  exact PtReal.hasCoarserSeparableMetrizableTopology (D := D)

/-- S000060 has P000189 false. -/
@[pibase_trait]
theorem not_sigmaConnectedSpace : ¬SigmaConnectedSpace PointedRationalExtension := by
  exact PtReal.not_sigmaConnectedSpace enum enum_injective range_enum dense_Dc.nonempty

/-- S000060 has P000205. -/
@[pibase_trait]
theorem cutPointSpace : CutPointSpace PointedRationalExtension := by
  exact PtReal.cutPointSpace dense_D

/-- S000060 has P000227. -/
@[pibase_trait]
theorem hasClosedDiscreteSubsetOfSizeContinuum :
    HasClosedDiscreteSubsetOfSizeContinuum PointedRationalExtension := by
  exact PtReal.hasClosedDiscreteSubsetOfSizeContinuum (by
    rw [Cardinal.mk_compl_of_infinite _ (by
      rw [Cardinal.mk_real]
      exact lt_of_le_of_lt (Cardinal.mk_le_aleph0_iff.2 countable_D.to_subtype)
        Cardinal.aleph0_lt_continuum), Cardinal.mk_real])

end PiBase.PointedRationalExtension
