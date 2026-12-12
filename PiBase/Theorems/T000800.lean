module

public import Mathlib
public import PiBase.Properties.Alpha1Space
public import PiBase.Properties.HasCofiniteTopology

/-!
# T000800: Has a cofinite topology ⇒ $\alpha_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a cofinite topology ⇒ $\alpha_1$ -/
@[pibase topology T000800]
theorem alpha1Space_of_hasCofiniteTopology (X : Type*) [TopologicalSpace X]
    [HasCofiniteTopology X] :
    Alpha1Space X := by
  have hX : ‹TopologicalSpace X› = .cofinite := HasCofiniteTopology.eq_cofinite
  refine ⟨fun x S hS => ⟨⋃ n, S n, subset_rfl, ?_, fun n => ?_⟩⟩
  · refine ⟨(hS 0).1.mono (Set.subset_iUnion S 0), Set.countable_iUnion fun n => (hS n).2.1, ?_⟩
    intro U hU
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
    have : Vᶜ.Finite := by
      rw [hX] at hVo
      exact hVo ⟨x, hxV⟩
    exact this.subset (fun y hy => fun hyV => hy.2 (hVU hyV))
  · simp only [Set.sdiff_eq_empty.2 (Set.subset_iUnion S n), Set.finite_empty]

end PiBase
