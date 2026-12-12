module

public import Mathlib
public import PiBase.Lemmas.Measurable
public import PiBase.Properties.CardinalityLtMeasurable
public import PiBase.Properties.RealcompactSpace

/-!
# T000394: Metrizable ∧ Realcompact ⇒ Cardinality less than every measurable cardinal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Metrizable ∧ Realcompact ⇒ Cardinality less than every measurable cardinal -/
@[pibase topology T000394]
theorem cardinalityLtMeasurable_of_metrizableSpace_of_realcompactSpace (X : Type*)
    [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [RealcompactSpace X] :
    CardinalityLtMeasurable X := by
  refine ⟨fun α hα ↦ ?_⟩
  by_contra! hle
  obtain ⟨j⟩ := (Cardinal.le_def _ _).1 hle
  have hc := continuum_lt_of_isMeasurableCardinalType hα
  obtain ⟨hκ, U, hfree, hcomp⟩ := hα
  obtain ⟨Γ, f, hf⟩ := RealcompactSpace.exists_closedEmbedding (X := X)
  -- every real function on `α` is constant on a member of `U`
  have hconst : ∀ g : α → ℝ, ∃ r, g ⁻¹' {r} ∈ U := by
    intro g
    by_contra! h
    have hS : Cardinal.mk (range fun r : ℝ ↦ (g ⁻¹' {r})ᶜ) < Cardinal.mk α := by
      have := Cardinal.mk_range_le_lift (f := fun r : ℝ ↦ (g ⁻¹' {r})ᶜ)
      rw [Cardinal.lift_uzero, Cardinal.mk_real, Cardinal.lift_continuum] at this
      exact this.trans_lt hc
    have := hcomp _ hS (forall_mem_range.2 fun r ↦ Ultrafilter.compl_mem_iff_notMem.2 (h r))
    rw [sInter_range] at this
    obtain ⟨a, ha⟩ := U.nonempty_of_mem this
    exact mem_iInter.1 ha (g a) rfl
  choose r hr using fun γ ↦ hconst fun a ↦ f (j a) γ
  have hlim : Tendsto (fun a ↦ f (j a)) (U : Filter α) (𝓝 r) := by
    rw [tendsto_pi_nhds]
    intro γ
    exact tendsto_const_nhds.congr' (Filter.mem_of_superset (hr γ) fun a ha ↦ (ha : _ = _).symm)
  have hmem : r ∈ closure (range f) :=
    mem_closure_of_tendsto hlim (.of_forall fun a ↦ mem_range_self _)
  rw [hf.isClosed_range.closure_eq] at hmem
  obtain ⟨x₀, rfl⟩ := hmem
  have hj : Tendsto j U (𝓝 x₀) := hf.isInducing.tendsto_nhds_iff.2 hlim
  let := TopologicalSpace.metrizableSpaceMetric X
  have hball : ∀ n : ℕ, j ⁻¹' Metric.ball x₀ (1 / (n + 1)) ∈ U := fun n ↦
    hj (Metric.ball_mem_nhds _ (by positivity))
  have hS : Cardinal.mk (range fun n : ℕ ↦ j ⁻¹' Metric.ball x₀ (1 / (n + 1))) <
      Cardinal.mk α :=
    (Cardinal.mk_le_aleph0_iff.2 (countable_range _).to_subtype).trans_lt hκ
  have hI := hcomp _ hS (forall_mem_range.2 hball)
  rw [sInter_range] at hI
  have hpt : ∀ b ∈ ⋂ n : ℕ, j ⁻¹' Metric.ball x₀ (1 / (n + 1)), j b = x₀ := by
    intro b hb
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
    exact (Metric.mem_ball.1 (mem_iInter.1 hb n)).not_gt hn
  obtain ⟨a, ha⟩ := U.nonempty_of_mem hI
  exact hfree a (Filter.mem_of_superset hI fun b hb ↦
    j.injective ((hpt b hb).trans (hpt a ha).symm))

end PiBase
