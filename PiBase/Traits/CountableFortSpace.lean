module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.OrdinalSpace
public import PiBase.Properties.CountablyInfinite
public import PiBase.Spaces.CountableFortSpace

/-!
# Traits of `CountableFortSpace` (S000020)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.CountableFortSpace

/-- S000020 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace CountableFortSpace :=
  inferInstance

/-- S000020 has P000181. -/
@[pibase_trait]
theorem countablyInfinite : CountablyInfinite CountableFortSpace where
  toCountable := inferInstance
  toInfinite := inferInstance

/-- S000020 has P000190. -/
@[pibase_trait]
theorem ordinalSpace : OrdinalSpace CountableFortSpace := by
  have e : CountableFortSpace ≃ₜ ℕ∞ :=
    OnePoint.equivOfIsEmbeddingOfRangeEq ⊤ _ ENat.isEmbedding_natCast (by
      ext x; induction x using ENat.recTopCoe <;> simp)
  have : OrdinalSpace ℕ∞ := ⟨⟨inferInstance, inferInstance, inferInstance⟩⟩
  obtain ⟨a, ⟨e'⟩⟩ := (ordinalSpace_iff_nonempty_homeomorph_Iio ℕ∞).1 this
  exact (ordinalSpace_iff_nonempty_homeomorph_Iio _).2 ⟨a, ⟨e.trans e'⟩⟩

/-- S000020 has P000203. -/
@[pibase_trait]
theorem almostDiscreteSpace : AlmostDiscreteSpace CountableFortSpace := by
  refine ⟨⟨OnePoint.infty, ?_, fun x hx ↦ ?_⟩⟩
  · rw [OnePoint.isOpen_iff_of_mem (mem_singleton _)]
    rintro ⟨-, h⟩
    have : CompactSpace ℕ := ⟨by simpa using h⟩
    have := finite_of_compact_of_discrete (X := ℕ)
    exact _root_.not_finite ℕ
  · induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe n =>
      rw [← image_singleton, OnePoint.isOpen_image_coe]
      exact isOpen_discrete _

end PiBase.CountableFortSpace
