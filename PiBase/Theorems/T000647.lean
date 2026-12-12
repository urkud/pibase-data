module

public import Mathlib
public import PiBase.Properties.LocallyFiniteSpace
public import PiBase.Properties.StronglyChoquetSpace

/-!
# T000647: Locally finite ⇒ Strongly Choquet
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally finite ⇒ Strongly Choquet -/
@[pibase topology T000647]
theorem stronglyChoquetSpace_of_locallyFiniteSpace (X : Type*) [TopologicalSpace X]
    [LocallyFiniteSpace X] :
    StronglyChoquetSpace X := by
  choose N hN hNfin using LocallyFiniteSpace.exists_finite (X := X)
  refine ⟨⟨fun n h ↦ if n = 0 then interior (N (h (Fin.last n)).1) ∩ (h (Fin.last n)).2
    else (h (Fin.last n)).2, fun n h ho hx ↦ ?_, ?_⟩⟩
  · by_cases hn : n = 0
    · simp only [hn, if_true]
      exact ⟨isOpen_interior.inter ho, ⟨mem_interior_iff_mem_nhds.2 (hN _), hx⟩, inter_subset_right⟩
    · simp [hn, ho, hx]
  intro m hm hsub
  have hsub' : ∀ n, (m (n + 1)).2 ⊆ (if n = 0 then interior (N (m n).1) ∩ (m n).2 else (m n).2) :=
    fun n ↦ by simpa using hsub n
  have hanti : ∀ n, (m (n + 1)).2 ⊆ (m n).2 := fun n ↦ by
    refine (hsub' n).trans ?_
    split_ifs
    · exact inter_subset_right
    · exact subset_rfl
  have hmono : Antitone fun n ↦ (m n).2 := antitone_nat_of_succ_le hanti
  have hfin : (m 1).2.Finite := by
    have h0 : (m 1).2 ⊆ interior (N (m 0).1) ∩ (m 0).2 := by simpa using hsub' 0
    exact (hNfin _).subset (h0.trans (inter_subset_left.trans interior_subset))
  have hV : (⋂ k, (m (k + 1)).2).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hk : ∀ x ∈ (m 1).2, ∃ k, x ∉ (m (k + 1)).2 := fun x hx ↦ by
      by_contra hc
      push_neg at hc
      have : x ∈ ⋂ k, (m (k + 1)).2 := mem_iInter.2 hc
      rw [hemp] at this; exact this
    choose! k hk using hk
    obtain ⟨K, hK⟩ := (hfin.image k).bddAbove
    have hxK : (m (K + 1)).1 ∈ (m 1).2 := hmono (by omega) (hm (K + 1)).2
    have := hmono (Nat.succ_le_succ (hK ⟨_, hxK, rfl⟩ : k (m (K + 1)).1 ≤ K))
      (hm (K + 1)).2
    exact hk _ hxK this
  obtain ⟨w, hw⟩ := hV
  refine ⟨w, mem_iInter.2 fun n ↦ ?_⟩
  cases n with
  | zero => exact hmono (Nat.zero_le 1) (mem_iInter.1 hw 0)
  | succ n => exact mem_iInter.1 hw n

end PiBase
