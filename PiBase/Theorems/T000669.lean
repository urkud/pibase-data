module

public import Mathlib
public import PiBase.Properties.MonotonicallyNormalSpace

/-!
# T000669: Metrizable ⇒ Monotonically normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Metrizable ⇒ Monotonically normal -/
@[pibase topology T000669]
theorem monotonicallyNormalSpace_of_metrizableSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] :
    MonotonicallyNormalSpace X := by
  letI := TopologicalSpace.metrizableSpaceMetric X
  refine { toT2Space := inferInstance, exists_operator := ?_ }
  refine ⟨fun A B ↦ {x | Metric.infEDist x A < Metric.infEDist x B}, ?_, ?_⟩
  · intro A B hA hB hAB
    refine ⟨isOpen_lt Metric.continuous_infEDist Metric.continuous_infEDist, ?_, ?_⟩
    · intro x hx
      have h0 : Metric.infEDist x A = 0 := (Metric.infEDist_zero_of_mem hx)
      have : x ∉ B := fun h ↦ Set.disjoint_left.1 hAB hx h
      have hpos : Metric.infEDist x B ≠ 0 := by
        rw [Ne, ← Metric.mem_closure_iff_infEDist_zero, hB.closure_eq]; exact this
      show Metric.infEDist x A < Metric.infEDist x B
      rw [h0]; exact pos_iff_ne_zero.2 hpos
    · have hcl : IsClosed {x | Metric.infEDist x A ≤ Metric.infEDist x B} :=
        isClosed_le Metric.continuous_infEDist Metric.continuous_infEDist
      intro x hx hxB
      have := closure_minimal (s := {x | Metric.infEDist x A < Metric.infEDist x B})
        (fun y (hy : Metric.infEDist y A < Metric.infEDist y B) ↦ hy.le) hcl hx
      have h0 : Metric.infEDist x B = 0 := Metric.infEDist_zero_of_mem hxB
      have : Metric.infEDist x A = 0 := le_antisymm (h0 ▸ this) bot_le
      rw [← Metric.mem_closure_iff_infEDist_zero, hA.closure_eq] at this
      exact Set.disjoint_left.1 hAB this hxB
  · intro A B A' B' _ _ _ _ _ _ hAA' hBB' x hx
    have h1 := Metric.infEDist_anti hAA' (x := x)
    have h2 := Metric.infEDist_anti hBB' (x := x)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hx h2)

end PiBase
