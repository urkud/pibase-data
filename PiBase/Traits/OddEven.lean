module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.CountablyInfinite
public import PiBase.Properties.LocallyFiniteSpace
public import PiBase.Properties.HasGroupTopology
public import PiBase.Properties.PseudocompactSpace
public import PiBase.Spaces.OddEven

/-!
# Traits of `OddEven` (S000005)

The topology of `OddEven` is induced by the map `n ↦ n / 2` to the discrete space `ℕ`;
we prove this first and derive all traits from it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.OddEven

/-- The Odd-Even topology is induced by `n ↦ n / 2` from the discrete topology on `ℕ`. -/
theorem generateFrom_eq_induced :
    generateFrom {S | ∃ k : ℕ, S = {2 * k, 2 * k + 1}} =
      induced (· / 2) (⊥ : TopologicalSpace ℕ) := by
  refine le_antisymm (fun s hs ↦ ?_) (le_generateFrom_iff_subset_isOpen.2 ?_)
  · obtain ⟨t, -, rfl⟩ := hs
    have : (· / 2) ⁻¹' t = ⋃ k ∈ t, ({2 * k, 2 * k + 1} : Set ℕ) := by
      ext n
      simp only [mem_preimage, mem_iUnion, mem_insert_iff, mem_singleton_iff, exists_prop]
      constructor
      · exact fun h ↦ ⟨n / 2, h, by omega⟩
      · rintro ⟨k, hk, rfl | rfl⟩ <;> simpa [Nat.mul_add_div] using hk
    rw [this]
    exact @isOpen_biUnion ℕ ℕ (generateFrom _) t _ fun k _ ↦
      isOpen_generateFrom_of_mem ⟨k, rfl⟩
  · rintro _ ⟨k, rfl⟩
    refine ⟨{k}, trivial, ?_⟩
    ext n
    simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
    omega

/-- The map `n ↦ n / 2` from `OddEven` to the discrete space `ℕ`. -/
def half (x : OddEven) : ℕ := WithTopology.ofTopology x / 2

theorem isInducing_half : IsInducing half := by
  rw [isInducing_iff]
  ext s
  rw [WithTopology.isOpen_iff]
  generalize hU : WithTopology.toTopology _ ⁻¹' s = U
  refine (show IsOpen[generateFrom {S | ∃ k : ℕ, S = {2 * k, 2 * k + 1}}] U ↔
      IsOpen[induced (· / 2) ⊥] U by rw [generateFrom_eq_induced]).trans ?_
  subst hU
  refine exists_congr fun t ↦ and_congr (iff_of_true trivial (isOpen_discrete _)) ?_
  exact (WithTopology.toTopology_surjective _).preimage_injective.eq_iff (a := half ⁻¹' t)

@[simp]
theorem half_toTopology (n : ℕ) : half (WithTopology.toTopology _ n) = n / 2 := rfl

/-- S000005 has P000002 false. -/
@[pibase_trait]
theorem not_t1Space : ¬T1Space OddEven := by
  intro h
  have : Inseparable (WithTopology.toTopology _ 0 : OddEven) (WithTopology.toTopology _ 1) :=
    isInducing_half.inseparable_iff.1 (by rfl)
  exact absurd (WithTopology.toTopology_injective _ this.eq) (by decide)

/-- S000005 has P000022 false. -/
@[pibase_trait]
theorem not_pseudocompactSpace : ¬PseudocompactSpace OddEven := by
  intro h
  obtain ⟨C, hC⟩ := h.bounded ⟨fun x ↦ (half x : ℝ),
    continuous_of_discreteTopology.comp isInducing_half.continuous⟩
  have := hC (WithTopology.toTopology _ (2 * (⌊C⌋₊ + 1)))
  simp only [ContinuousMap.coe_mk, half_toTopology, Nat.mul_div_cancel_left _ two_pos,
    Nat.cast_add, Nat.cast_one] at this
  rw [abs_of_nonneg (by positivity)] at this
  exact (Nat.lt_floor_add_one C).not_ge this

/-- The map `OddEven → ℤ` used to transfer the group structure. -/
def halfInt (x : OddEven) : ℤ := Equiv.intEquivNat.symm (half x)

theorem isInducing_halfInt : IsInducing halfInt :=
  .of_comp (continuous_of_discreteTopology.comp isInducing_half.continuous)
    (continuous_of_discreteTopology (f := Equiv.intEquivNat)) <| by
      convert isInducing_half using 1
      ext x
      simp [halfInt]

/-- An equivalence between `OddEven` and `ℤ × ZMod 2` (as a multiplicative group) such that
the first component is `halfInt`. -/
def equivGroup : OddEven ≃ Multiplicative (ℤ × ZMod 2) :=
  (WithTopology.equiv ℕ _).trans <| (Nat.divModEquiv 2).trans <|
    (Equiv.prodCongr Equiv.intEquivNat.symm (Equiv.refl _)).trans Multiplicative.ofAdd

theorem halfInt_eq (x : OddEven) : halfInt x = (equivGroup x).toAdd.1 := rfl

/-- S000005 has P000087. The group structure is transferred from `ℤ × ZMod 2` along
`equivGroup`; note that `OddEven` already carries the multiplication of `ℕ`, so we pass the group
structure explicitly. -/
@[pibase_trait]
theorem hasGroupTopology : HasGroupTopology OddEven := by
  have hc := isInducing_halfInt.continuous
  refine ⟨equivGroup.group, @IsTopologicalGroup.mk _ _ equivGroup.group
    (@ContinuousMul.mk _ _ equivGroup.group.toMul ?_)
    (@ContinuousInv.mk _ _ equivGroup.group.toInv ?_)⟩
  · rw [isInducing_halfInt.continuous_iff]
    refine ((hc.comp continuous_fst).add (hc.comp continuous_snd)).congr fun p ↦ ?_
    change _ = (equivGroup (equivGroup.symm (equivGroup p.1 * equivGroup p.2))).toAdd.1
    simp [halfInt_eq]
  · rw [isInducing_halfInt.continuous_iff]
    refine hc.neg.congr fun x ↦ ?_
    change _ = (equivGroup (equivGroup.symm (equivGroup x)⁻¹)).toAdd.1
    simp [halfInt_eq]

/-- S000005 has P000094. -/
@[pibase_trait]
theorem locallyFiniteSpace : LocallyFiniteSpace OddEven where
  exists_finite x := by
    refine ⟨half ⁻¹' {half x}, (isOpen_discrete _).preimage isInducing_half.continuous
      |>.mem_nhds rfl, ?_⟩
    refine ((finite_Iio (2 * half x + 2)).preimage
      (WithTopology.ofTopology_injective _).injOn).subset fun y hy ↦ ?_
    simp only [mem_preimage, mem_singleton_iff, half, mem_Iio] at hy ⊢
    omega

/-- S000005 has P000181. -/
@[pibase_trait]
theorem countablyInfinite : CountablyInfinite OddEven where
  toCountable := Countable.of_equiv _ (WithTopology.equiv ℕ _).symm

end PiBase.OddEven
