module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Lemmas.AlmostDiscreteSemiregular

/-!
# T000671: Almost discrete ∧ ¬Semiregular ⇒ Extremally disconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ∧ ¬Semiregular ⇒ Extremally disconnected -/
@[pibase topology T000671]
theorem extremallyDisconnected_of_almostDiscreteSpace_of_not_semiregularSpace (X : Type*)
    [TopologicalSpace X] [AlmostDiscreteSpace X] (h : ¬SemiregularSpace X) :
    ExtremallyDisconnected X := by
  obtain ⟨p, x, hxp, hiso, hopen, hcl⟩ :=
    exists_of_almostDiscreteSpace_of_not_semiregularSpace h
  refine ⟨fun U hU ↦ ?_⟩
  have hxU : ∀ V : Set X, IsOpen V → p ∈ V → x ∈ V := fun V hV hpV ↦ by
    obtain ⟨w, hw, hwx⟩ := mem_closure_iff.1 hcl V hV hpV
    exact (mem_singleton_iff.1 hwx) ▸ hw
  by_cases hxu : x ∈ U
  · have : closure U = U ∪ {x, p} := by
      refine subset_antisymm (fun y hy ↦ ?_) ?_
      · by_cases hyp : y = p
        · exact Or.inr (Or.inr hyp)
        · left
          obtain ⟨z, hz, hzu⟩ := mem_closure_iff.1 hy {y} (hiso y hyp) rfl
          exact (mem_singleton_iff.1 hz) ▸ hzu
      · rintro y (hy | rfl | rfl)
        · exact subset_closure hy
        · exact subset_closure hxu
        · exact closure_mono (singleton_subset_iff.2 hxu) hcl
    rw [this]; exact hU.union hopen
  · have : closure U = U := by
      refine subset_antisymm (fun y hy ↦ ?_) subset_closure
      by_cases hyp : y = p
      · subst hyp
        obtain ⟨w, hw, hwx⟩ := mem_closure_iff.1 hy {x, y} hopen (by simp)
        rcases hw with rfl | rfl
        · exact absurd hwx hxu
        · exact absurd (hxU U hU hwx) hxu
      · obtain ⟨z, hz, hzu⟩ := mem_closure_iff.1 hy {y} (hiso y hyp) rfl
        exact (mem_singleton_iff.1 hz) ▸ hzu
    rw [this]; exact hU

end PiBase
