module

public import Mathlib
public import PiBase.Properties.MonotonicallyNormalSpace

/-!
# T000667: Monotonically normal ⇒ $T_5$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Monotonically normal ⇒ $T_5$ -/
@[pibase topology T000667]
theorem t5Space_of_monotonicallyNormalSpace (X : Type*) [TopologicalSpace X]
    [MonotonicallyNormalSpace X] :
    T5Space X := by
  obtain ⟨G, hG, hmono⟩ := MonotonicallyNormalSpace.exists_operator (X := X)
  have hcn : CompletelyNormalSpace X := by
    refine ⟨fun s t hst hst' ↦ ?_⟩
    rw [← separatedNhds_iff_disjoint]
    have hxB : ∀ x ∈ s, x ∉ closure t := fun x hx ↦ Set.disjoint_left.1 hst' hx
    have hyA : ∀ y ∈ t, y ∉ closure s := fun y hy ↦ Set.disjoint_right.1 hst hy
    have hdj : ∀ x y : X, x ∈ s → y ∈ t → Disjoint ({y} : Set X) {x} := by
      intro x y hx hy
      have hxy : y ≠ x := fun h ↦ hxB x hx (h ▸ subset_closure hy)
      simpa using hxy
    refine ⟨⋃ x ∈ s, G {x} (closure t) \ closure (G (closure t) {x}),
      ⋃ y ∈ t, G {y} (closure s) \ closure (G (closure s) {y}),
      isOpen_biUnion fun x hx ↦ (hG _ _ isClosed_singleton isClosed_closure
        (by simpa using hxB x hx)).1.sdiff isClosed_closure,
      isOpen_biUnion fun y hy ↦ (hG _ _ isClosed_singleton isClosed_closure
        (by simpa using hyA y hy)).1.sdiff isClosed_closure, ?_, ?_, ?_⟩
    · intro x hx
      refine mem_biUnion hx ⟨(hG _ _ isClosed_singleton isClosed_closure
        (by simpa using hxB x hx)).2.1 rfl, fun hcl ↦ ?_⟩
      exact (hG _ _ isClosed_closure isClosed_singleton
        (by simpa using hxB x hx)).2.2 hcl rfl
    · intro y hy
      refine mem_biUnion hy ⟨(hG _ _ isClosed_singleton isClosed_closure
        (by simpa using hyA y hy)).2.1 rfl, fun hcl ↦ ?_⟩
      exact (hG _ _ isClosed_closure isClosed_singleton
        (by simpa using hyA y hy)).2.2 hcl rfl
    · rw [Set.disjoint_left]
      intro z hzU hzV
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hzU
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hzV
      have hyt : y ∈ closure t := subset_closure hy
      have hxs : x ∈ closure s := subset_closure hx
      have h1 : G {y} (closure s) ⊆ G {y} {x} :=
        hmono _ _ _ _ isClosed_singleton isClosed_closure (by simpa using hyA y hy)
          isClosed_singleton isClosed_singleton (hdj x y hx hy) subset_rfl
          (singleton_subset_iff.2 hxs)
      have h2 : G {y} {x} ⊆ G (closure t) {x} :=
        hmono _ _ _ _ isClosed_singleton isClosed_singleton (hdj x y hx hy)
          isClosed_closure isClosed_singleton (by simpa using hxB x hx)
          (singleton_subset_iff.2 hyt) subset_rfl
      exact hzx.2 (subset_closure (h2 (h1 hzy.1)))
  exact { toT1Space := inferInstance, toCompletelyNormalSpace := hcn }

end PiBase
