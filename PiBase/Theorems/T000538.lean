module

public import Mathlib
public import PiBase.Properties.PSpace
public import PiBase.Properties.PseudoradialSpace
public import PiBase.Properties.SequentiallyDiscreteSpace

/-!
# T000538: Pseudoradial ∧ Sequentially discrete ⇒ P-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Pseudoradial ∧ Sequentially discrete ⇒ P-space -/
@[pibase topology T000538]
theorem pSpace_of_pseudoradialSpace_of_sequentiallyDiscreteSpace (X : Type*) [TopologicalSpace X]
    [PseudoradialSpace X] [SequentiallyDiscreteSpace X] :
    PSpace X := by
  refine ⟨fun U hU ↦ ?_⟩
  rw [← isClosed_compl_iff, compl_iInter]
  refine PseudoradialSpace.isClosed _ fun ι _ _ _ _ s p hs hp ↦ ?_
  by_cases hfreq : ∃ n, ∃ᶠ i in atTop, s i ∈ (U n)ᶜ
  · obtain ⟨n, hn⟩ := hfreq
    exact mem_iUnion.2 ⟨n, (hU n).isClosed_compl.closure_subset
      (mem_closure_of_frequently_of_tendsto hn hp)⟩
  push Not at hfreq
  simp only [eventually_atTop] at hfreq
  choose i hi using hfreq
  let j : ℕ → ι := fun k ↦ Nat.rec (i 0) (fun k jk ↦ max jk (i (k + 1))) k
  have hj0 : ∀ k, i k ≤ j k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hjmono : Monotone j := monotone_nat_of_le_succ fun k ↦ le_max_left (j k) _
  have hjt : Tendsto j atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b ↦ by_contra fun hb ↦ ?_
    push Not at hb
    have hlt : ∀ k, j k < b := fun k ↦ by
      obtain ⟨k', hk', hlt⟩ := hb k
      exact (hjmono hk').trans_lt hlt
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hs b)
    exact hi m b ((hj0 m).trans (hlt m).le) hm
  obtain ⟨y, hy⟩ := SequentiallyDiscreteSpace.eventually_eq (s ∘ j) p (hp.comp hjt)
  obtain ⟨k, hk⟩ := hy.exists
  obtain ⟨m, hm⟩ := mem_iUnion.1 (hs (j k))
  refine mem_iUnion.2 ⟨m, (hU m).isClosed_compl.closure_subset
    (mem_closure_of_frequently_of_tendsto ?_ (hp.comp hjt))⟩
  refine (hy.mono fun l hl ↦ ?_).frequently
  rw [hl, ← hk]
  exact hm

end PiBase
