module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.OrdinalSpace
public import PiBase.Spaces.OrdinalOmegaPlusOmega

/-!
# Traits of `OrdinalOmegaPlusOmega` (S000033)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Ordinal Order
open scoped Cardinal

namespace PiBase.OrdinalOmegaPlusOmega

/-- The only limit ordinal below `ω + ω` is `ω`. -/
theorem eq_omega0_of_isSuccLimit {a : Ordinal} (h : a < ω + ω) (ha : IsSuccLimit a) : a = ω := by
  obtain ⟨k, rfl⟩ := isSuccPrelimit_iff_omega0_dvd.1 ha.isSuccPrelimit
  rw [← Ordinal.mul_two, mul_lt_mul_iff_right₀ omega0_pos] at h
  have hk : k ≠ 0 := by rintro rfl; simp at ha
  have : k ≤ 1 := by
    simpa [← one_add_one_eq_two, ← Order.succ_eq_add_one, Order.lt_succ_iff] using h
  simp [le_antisymm this (one_le_iff_ne_zero.2 hk)]

theorem isOpen_singleton_iff (x : OrdinalOmegaPlusOmega) :
    IsOpen {x} ↔ ¬IsSuccLimit x.val := by
  have he : IsOpenEmbedding (Subtype.val : OrdinalOmegaPlusOmega → Ordinal) :=
    isOpen_Iio.isOpenEmbedding_subtypeVal
  rw [he.isOpen_iff_image_isOpen, image_singleton, SuccOrder.isOpen_singleton_iff]

/-- S000033 has P000016 false. -/
@[pibase_trait]
theorem not_compactSpace : ¬CompactSpace OrdinalOmegaPlusOmega := by
  intro h
  have hc : IsCompact (Iio (ω + ω) : Set Ordinal.{0}) := by
    simpa [Iio_def] using isCompact_univ.image
      (f := (Subtype.val : OrdinalOmegaPlusOmega → Ordinal)) continuous_subtypeVal
  obtain ⟨a, ha, hmax⟩ := hc.exists_isGreatest ⟨0, lt_add_of_pos_right _ omega0_pos |>.trans'
    omega0_pos⟩
  have : succ a < ω + ω := (isSuccLimit_add ω isSuccLimit_omega0).succ_lt ha
  exact (lt_succ a).not_ge (hmax this)

/-- S000033 has P000057. -/
@[pibase_trait]
theorem countable : Countable OrdinalOmegaPlusOmega := by
  rw [← Cardinal.mk_le_aleph0_iff,
    show OrdinalOmegaPlusOmega = Iio (ω + ω) from rfl, Ordinal.cardinalMk_Iio]
  simp

/-- S000033 has P000190. -/
@[pibase_trait]
theorem ordinalSpace : OrdinalSpace OrdinalOmegaPlusOmega :=
  ⟨⟨inferInstance, inferInstance, orderTopology_of_ordConnected (t := Iio (ω + ω))⟩⟩

/-- S000033 has P000203. -/
@[pibase_trait]
theorem almostDiscreteSpace : AlmostDiscreteSpace OrdinalOmegaPlusOmega := by
  refine ⟨⟨⟨ω, lt_add_of_pos_right _ omega0_pos⟩, ?_, fun x hx ↦ ?_⟩⟩
  · rw [isOpen_singleton_iff, not_not]
    exact isSuccLimit_omega0
  · rw [isOpen_singleton_iff]
    exact fun h ↦ hx (Subtype.ext (eq_omega0_of_isSuccLimit x.2 h))

end PiBase.OrdinalOmegaPlusOmega
