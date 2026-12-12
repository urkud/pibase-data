module

public import Mathlib
public import PiBase.Properties.HereditarilyConnectedSpace
public import PiBase.Properties.StronglyChoquetSpace

/-!
# T000646: Hereditarily connected ∧ ¬Separable ⇒ Strongly Choquet
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily connected ∧ ¬Separable ⇒ Strongly Choquet -/
@[pibase topology T000646]
theorem stronglyChoquetSpace_of_hereditarilyConnectedSpace_of_not_separableSpace (X : Type*)
    [TopologicalSpace X] [HereditarilyConnectedSpace X] (h : ¬TopologicalSpace.SeparableSpace X) :
    StronglyChoquetSpace X := by
  refine ⟨⟨fun n h ↦ (h (Fin.last n)).2, fun n h ho hx ↦ ⟨ho, hx, subset_rfl⟩, ?_⟩⟩
  intro m hm _
  have hnd : ¬ Dense (range fun n ↦ (m n).1) := fun hd ↦
    h ⟨⟨_, countable_range _, hd⟩⟩
  rw [dense_iff_inter_open] at hnd
  push_neg at hnd
  obtain ⟨W, hW, ⟨w0, hw0⟩, hWd⟩ := hnd
  refine ⟨w0, mem_iInter.2 fun n ↦ ?_⟩
  have hxW : (m n).1 ∉ W := fun hx ↦ by
    have : (m n).1 ∈ W ∩ range fun n ↦ (m n).1 := ⟨hx, n, rfl⟩
    rw [hWd] at this; exact this
  obtain ⟨z, hz, hzU, hzW⟩ := HereditarilyConnectedSpace.isPreconnected ({w0, (m n).1} : Set X)
    (m n).2 W (hm n).1 hW (by
      intro z hz
      rcases hz with rfl | rfl
      · exact Or.inr hw0
      · exact Or.inl (hm n).2) ⟨(m n).1, by simp, (hm n).2⟩ ⟨w0, by simp, hw0⟩
  rcases hz with rfl | rfl
  · exact hzU
  · exact absurd hzW hxW

end PiBase
