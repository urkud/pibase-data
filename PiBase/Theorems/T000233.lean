module

public import Mathlib
public import PiBase.Properties.EmbeddableInReal

/-!
# T000233: Connected ∧ Embeddable in $\mathbb R$ ⇒ Locally path connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Connected ∧ Embeddable in $\mathbb R$ ⇒ Locally path connected -/
@[pibase topology T000233]
theorem locallyPathConnectedSpace_of_preconnectedSpace_of_embeddableInReal (X : Type*)
    [TopologicalSpace X] [PreconnectedSpace X] [EmbeddableInReal X] :
    LocallyPathConnectedSpace X := by
  obtain ⟨f, hf⟩ := EmbeddableInReal.exists_embedding (X := X)
  have hS : (range f).OrdConnected := (isPreconnected_range hf.continuous).ordConnected
  have : LocallyPathConnectedSpace (range f) := by
    refine .of_bases (fun x ↦ IsInducing.subtypeVal.basis_nhds Metric.nhds_basis_ball)
      fun x ε hε ↦ ?_
    have hc : Convex ℝ (range f ∩ Metric.ball (x : ℝ) ε) := by
      rw [convex_iff_ordConnected, Real.ball_eq_Ioo]
      infer_instance
    have := (hc.isPathConnected ⟨x, x.2, Metric.mem_ball_self hε⟩).preimage_coe
      inter_subset_left
    convert this using 1
    ext y
    simp
  exact hf.toHomeomorph.symm.locallyPathConnectedSpace

end PiBase
