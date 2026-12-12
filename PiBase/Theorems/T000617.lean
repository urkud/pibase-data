module

public import Mathlib
public import PiBase.Properties.HasGenericPoint
public import PiBase.Properties.StronglyChoquetSpace

/-!
# T000617: Has a generic point ⇒ Strongly Choquet
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a generic point ⇒ Strongly Choquet -/
@[pibase topology T000617]
theorem stronglyChoquetSpace_of_hasGenericPoint (X : Type*) [TopologicalSpace X]
    [HasGenericPoint X] :
    StronglyChoquetSpace X := by
  obtain ⟨p, hp⟩ := HasGenericPoint.exists_genericPoint (X := X)
  have hd : ∀ U : Set X, IsOpen U → U.Nonempty → p ∈ U := by
    intro U hU ⟨y, hy⟩
    by_contra hpU
    have : closure {p} ⊆ Uᶜ := closure_minimal (by simpa using hpU) hU.isClosed_compl
    rw [hp] at this
    exact this (mem_univ y) hy
  refine ⟨⟨fun n h => (h (Fin.last n)).2, fun n h _ hx => ⟨‹_›, hx, subset_rfl⟩, ?_⟩⟩
  intro m hm _
  exact ⟨p, mem_iInter.2 fun n => hd _ (hm n).1 ⟨_, (hm n).2⟩⟩

end PiBase
