module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.StronglyChoquetSpace

/-!
# T000644: Almost discrete ⇒ Strongly Choquet
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ⇒ Strongly Choquet -/
@[pibase topology T000644]
theorem stronglyChoquetSpace_of_almostDiscreteSpace (X : Type*) [TopologicalSpace X]
    [AlmostDiscreteSpace X] :
    StronglyChoquetSpace X := by
  classical
  obtain ⟨p, -, hiso⟩ := AlmostDiscreteSpace.exists_point (X := X)
  let s : X → Set X → Set X := fun x U ↦ if x = p then U else {x}
  have hs : ∀ x U, IsOpen U → x ∈ U → IsOpen (s x U) ∧ x ∈ s x U ∧ s x U ⊆ U := by
    intro x U hU hx
    by_cases h : x = p
    · subst h; simp [s, hU, hx]
    · simp [s, h, hiso x h, hx]
  refine ⟨⟨fun n h ↦ s (h (Fin.last n)).1 (h (Fin.last n)).2, fun n h ho hx ↦ hs _ _ ho hx, ?_⟩⟩
  intro m hm hsub
  have hsub' : ∀ n, (m (n + 1)).2 ⊆ s (m n).1 (m n).2 := fun n ↦ by simpa using hsub n
  have hanti : ∀ n, (m (n + 1)).2 ⊆ (m n).2 := fun n ↦
    (hsub' n).trans (hs _ _ (hm n).1 (hm n).2).2.2
  have hmono : Antitone fun n ↦ (m n).2 := antitone_nat_of_succ_le hanti
  by_cases hall : ∀ n, (m n).1 = p
  · exact ⟨p, mem_iInter.2 fun n ↦ hall n ▸ (hm n).2⟩
  · push_neg at hall
    obtain ⟨n, hn⟩ := hall
    refine ⟨(m n).1, mem_iInter.2 fun k ↦ ?_⟩
    rcases le_or_gt k n with hk | hk
    · exact hmono hk (hm n).2
    · have h1 : (m k).2 ⊆ {(m n).1} :=
        (hmono (Nat.succ_le_of_lt hk : n + 1 ≤ k)).trans ((hsub' n).trans (by simp [s, hn]))
      have := h1 (hm k).2
      rw [mem_singleton_iff] at this
      rw [← this]
      exact (hm k).2

end PiBase
