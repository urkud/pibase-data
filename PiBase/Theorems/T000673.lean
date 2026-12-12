module

public import Mathlib
public import PiBase.Properties.BasicallyDisconnectedSpace
public import PiBase.Properties.CozeroComplementedSpace

/-!
# T000673: Basically disconnected ⇒ Cozero complemented
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Basically disconnected ⇒ Cozero complemented -/
@[pibase topology T000673]
theorem cozeroComplementedSpace_of_basicallyDisconnectedSpace (X : Type*) [TopologicalSpace X]
    [BasicallyDisconnectedSpace X] :
    CozeroComplementedSpace X := by
  refine ⟨fun f ↦ ?_⟩
  have hopen : IsOpen (closure {x | 0 < |f x|}) :=
    BasicallyDisconnectedSpace.isOpen_closure ⟨fun x ↦ |f x|, by fun_prop⟩
  have hclop : IsClopen (closure {x | f x ≠ 0}) := by
    have : {x | f x ≠ 0} = {x | 0 < |f x|} := by ext x; simp
    rw [this]; exact ⟨isClosed_closure, hopen⟩
  classical
  let g : C(X, ℝ) := ⟨fun x ↦ if x ∈ closure {x | f x ≠ 0} then 0 else 1, by
    refine Continuous.if (fun a ha ↦ ?_) continuous_const continuous_const
    have := hclop.frontier_eq
    rw [show {x | x ∈ closure {x | f x ≠ 0}} = closure {x | f x ≠ 0} from rfl, this] at ha
    exact absurd ha (by simp)⟩
  have hg : ∀ x, g x ≠ 0 ↔ x ∉ closure {x | f x ≠ 0} := by
    intro x; by_cases h : x ∈ closure {x | f x ≠ 0} <;> simp [g, h]
  refine ⟨g, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx hxg
    exact (hg x).1 hxg (subset_closure hx)
  · rw [dense_iff_closure_eq, eq_univ_iff_forall]
    intro x
    by_cases h : x ∈ closure {x | f x ≠ 0}
    · exact closure_mono subset_union_left h |> fun h' ↦ by simpa using h'
    · exact subset_closure (Or.inr ((hg x).2 h))

end PiBase
