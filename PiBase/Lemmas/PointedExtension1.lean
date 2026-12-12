module

public import Mathlib
public import PiBase.Lemmas.PointedExtension
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.TotallyPathDisconnectedSpace
public import PiBase.Properties.PseudocompactSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Properties.CutPointSpace
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.HasCoarserSeparableMetrizableTopology
public import PiBase.Properties.SigmaRelativelyCompactSpace

/-!
# Generic traits of the pointed extensions of `ℝ`

Properties of `PtReal D` for suitable `D ⊆ ℝ`.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

namespace PtReal

variable {D : Set ℝ}

section Dense2

variable (hD : Dense D) (hDc : Dense Dᶜ)
include hD

omit hDc in
lemma not_biconnectedSpace : ¬BiconnectedSpace (PtReal D) := by
  intro h
  have key : ∀ c : ℝ, IsPreconnected (r ⁻¹' Iic c : Set (PtReal D)) := fun c ↦ by
    refine (isPreconnected_preimage_r hD (isOpen_Iio (a := c)) isPreconnected_Iio).subset_closure
      (fun y hy ↦ le_of_lt hy) fun y (hy : r y ≤ c) ↦ ?_
    rw [mem_closure_iff]
    intro o ho hyo
    obtain ⟨V, hV, hyV, hVo⟩ := exists_isOpen_of_mem_isOpen ho hyo
    have hne : (V ∩ Iio c).Nonempty := by
      rcases hy.lt_or_eq with hlt | heq
      · exact ⟨r y, hyV, hlt⟩
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hyV
        refine ⟨r y - ε / 2, hball ?_, show r y - ε / 2 < c by linarith⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (by positivity)]
        linarith
    obtain ⟨d, hd, hdD⟩ := hD.inter_open_nonempty _ (hV.inter isOpen_Iio) hne
    exact ⟨mk d, hVo ⟨hd.1, hdD⟩, hd.2⟩
  refine h.not_partition (r ⁻¹' Iic 0) (r ⁻¹' Ioi 0) ?_ ?_ (key 0)
    (isPreconnected_preimage_r hD isOpen_Ioi isPreconnected_Ioi) ?_ ?_
  · rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd (hx : r x ≤ 0) (not_le.2 hx')
  · ext x
    simp only [mem_union, mem_preimage, mem_Iic, mem_Ioi, mem_univ, iff_true]
    exact le_or_gt _ _
  · exact ⟨mk 0, show (0 : ℝ) ≤ 0 from le_rfl, mk (-1), show (-1 : ℝ) ≤ 0 by norm_num,
      fun h ↦ by simpa using congrArg r h⟩
  · exact ⟨mk 1, show (0 : ℝ) < 1 from one_pos, mk 2, show (0 : ℝ) < 2 by norm_num,
      fun h ↦ by simpa using congrArg r h⟩
include hDc

lemma totallyPathDisconnectedSpace : TotallyPathDisconnectedSpace (PtReal D) := by
  refine ⟨fun γ s t ↦ ?_⟩
  by_contra hne
  set f : unitInterval → ℝ := fun u ↦ r (γ u) with hf
  have hfc : Continuous f := continuous_r.comp γ.continuous
  have hfne : f s ≠ f t := fun h ↦ hne (r_injective h)
  have hconn : IsPreconnected (range f) := isPreconnected_range hfc
  have hex : ∃ a b, a < b ∧ Ioo a b ⊆ range f := by
    rcases lt_or_gt_of_ne hfne with hlt | hlt
    · exact ⟨_, _, hlt, Ioo_subset_Icc_self.trans (hconn.Icc_subset ⟨s, rfl⟩ ⟨t, rfl⟩)⟩
    · exact ⟨_, _, hlt, Ioo_subset_Icc_self.trans (hconn.Icc_subset ⟨t, rfl⟩ ⟨s, rfl⟩)⟩
  obtain ⟨a, b, hab, hsub⟩ := hex
  obtain ⟨d, hdD, hdab⟩ := hD.exists_between hab
  set C : Set unitInterval := γ ⁻¹' (r ⁻¹' Dᶜ) with hC
  have hCc : IsClosed C := by
    have : (r ⁻¹' Dᶜ : Set (PtReal D)) = (r ⁻¹' D)ᶜ := rfl
    rw [hC, this]
    exact (isOpen_preimage_r_D.isClosed_compl).preimage γ.continuous
  have hcl : IsClosed (f '' C) := (hCc.isCompact.image hfc).isClosed
  have hdn : d ∉ f '' C := by
    rintro ⟨u, hu, rfl⟩
    exact hu hdD
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl d hdn
  obtain ⟨z, hzc, hz⟩ := hDc.exists_between
    (show max a (d - ε) < min b (d + ε) from
      max_lt (lt_min hab (by linarith [hdab.1])) (lt_min (by linarith [hdab.2]) (by linarith)))
  obtain ⟨u, hu⟩ := hsub ⟨(le_max_left _ _).trans_lt hz.1, hz.2.trans_le (min_le_left _ _)⟩
  have hzball : z ∈ Metric.ball d ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · linarith [(le_max_right _ _).trans_lt hz.1]
    · linarith [hz.2.trans_le (min_le_right _ _)]
  refine hball hzball ⟨u, ?_, hu⟩
  show r (γ u) ∈ Dᶜ
  rw [show r (γ u) = z from hu]
  exact hzc

end Dense2

lemma not_pseudocompactSpace : ¬PseudocompactSpace (PtReal D) := by
  rintro ⟨h⟩
  obtain ⟨C, hC⟩ := h ⟨r, continuous_r⟩
  have := hC (mk (|C| + 1))
  simp only [ContinuousMap.coe_mk, r_mk] at this
  rw [abs_of_pos (by positivity)] at this
  linarith [le_abs_self C]

lemma hasCoarserSeparableMetrizableTopology :
    HasCoarserSeparableMetrizableTopology (PtReal D) := by
  refine ⟨⟨TopologicalSpace.induced r inferInstance, continuous_iff_le_induced.1 continuous_r, ?_,
    ?_⟩⟩
  · let _ : TopologicalSpace (PtReal D) := TopologicalSpace.induced r inferInstance
    have : IsInducing (r : PtReal D → ℝ) := ⟨rfl⟩
    have := this.secondCountableTopology
    exact inferInstance
  · let _ : TopologicalSpace (PtReal D) := TopologicalSpace.induced r inferInstance
    exact (IsEmbedding.mk ⟨rfl⟩ r_injective).metrizableSpace

end PtReal

end PiBase
