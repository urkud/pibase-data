module

public import Mathlib
public import PiBase.Properties.HasDispersionPoint
public import PiBase.Properties.TotallyPathDisconnectedSpace

/-!
# T000426: $T_1$ ∧ Has a dispersion point ⇒ Totally path disconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_1$ ∧ Has a dispersion point ⇒ Totally path disconnected -/
@[pibase topology T000426]
theorem totallyPathDisconnectedSpace_of_t1Space_of_hasDispersionPoint (X : Type*)
    [TopologicalSpace X] [T1Space X] [HasDispersionPoint X] :
    TotallyPathDisconnectedSpace X := by
  obtain ⟨p, hp⟩ := HasDispersionPoint.exists_dispersionPoint (X := X)
  -- preconnected subsets of `{p}ᶜ` are subsingletons
  have key : ∀ S : Set X, IsPreconnected S → S ⊆ {p}ᶜ → S.Subsingleton := by
    intro S hS hSp
    have hpre : IsPreconnected (((↑) : ({p}ᶜ : Set X) → X) ⁻¹' S) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hSp]
      exact hS
    have := hpre.subsingleton
    have h2 := this.image ((↑) : ({p}ᶜ : Set X) → X)
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hSp] at h2
  refine ⟨fun γ s t ↦ ?_⟩
  set g : ℝ → X := fun r ↦ γ (projIcc 0 1 zero_le_one r)
  have hg : Continuous g := γ.continuous.comp continuous_projIcc
  suffices ∀ a b : ℝ, g a = g b by
    simpa [g, projIcc_val] using this s t
  by_cases hall : ∀ r, g r = p
  · intro a b
    rw [hall a, hall b]
  push Not at hall
  obtain ⟨r, hr⟩ := hall
  have hclopen : IsClopen (g ⁻¹' {g r}) := by
    refine ⟨isClosed_singleton.preimage hg, isOpen_iff_mem_nhds.2 fun u hu ↦ ?_⟩
    have hu' : g u ≠ p := by rw [show g u = g r from hu]; exact hr
    have hW : g ⁻¹' {p}ᶜ ∈ 𝓝 u := (isOpen_compl_singleton.preimage hg).mem_nhds hu'
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
    refine mem_of_superset (Metric.ball_mem_nhds u hε) fun v hv ↦ ?_
    have hsub := key (g '' Metric.ball u ε)
      ((convex_ball u ε).isPreconnected.image g hg.continuousOn)
      (image_subset_iff.2 hball)
    have : g v = g u := hsub (mem_image_of_mem g hv)
      (mem_image_of_mem g (Metric.mem_ball_self hε))
    rw [mem_preimage, this]
    exact hu
  have := hclopen.eq_univ ⟨r, rfl⟩
  intro a b
  have ha : a ∈ g ⁻¹' {g r} := this ▸ mem_univ a
  have hb : b ∈ g ⁻¹' {g r} := this ▸ mem_univ b
  exact ha.trans hb.symm

end PiBase
