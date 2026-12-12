module

public import Mathlib
public import PiBase.Properties.HasGDeltaPoints
public import PiBase.Properties.PseudoradialSpace

/-!
# T000725: Pseudoradial ∧ Has points $G_\delta$ ⇒ Sequential
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Pseudoradial ∧ Has points $G_\delta$ ⇒ Sequential -/
@[pibase topology T000725]
theorem sequentialSpace_of_pseudoradialSpace_of_hasGDeltaPoints (X : Type*) [TopologicalSpace X]
    [PseudoradialSpace X] [HasGDeltaPoints X] :
    SequentialSpace X := by
  refine ⟨fun A hA => PseudoradialSpace.isClosed A ?_⟩
  intro ι _ _ _ _ s p hsA hs
  obtain ⟨U, hUo, hU⟩ := (HasGDeltaPoints.isGδ_singleton p).eq_iInter_nat
  by_cases hcof : ∃ f : ℕ → ι, ∀ j, ∃ n, j ≤ f n
  · obtain ⟨f, hf⟩ := hcof
    let g : ℕ → ι := fun n => (Finset.range (n + 1)).sup' ⟨0, by simp⟩ f
    have hfg : ∀ n, f n ≤ g n := fun n =>
      Finset.le_sup' f (Finset.mem_range.2 (Nat.lt_succ_self n))
    have hg : Tendsto g atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro j
      obtain ⟨m, hm⟩ := hf j
      refine ⟨m, fun n hn => hm.trans ((hfg m).trans ?_)⟩
      exact Finset.sup'_mono f (Finset.range_mono (by omega)) ⟨0, by simp⟩ |>.trans_eq' rfl
    exact hA (x := s ∘ g) (fun n => hsA _) (hs.comp hg)
  · push Not at hcof
    have hev : ∀ n, ∃ a, ∀ b, a ≤ b → s b ∈ U n := fun n => by
      have hUn : U n ∈ 𝓝 p := (hUo n).mem_nhds (by
        have : p ∈ ({p} : Set X) := rfl
        rw [hU] at this; exact mem_iInter.1 this n)
      exact eventually_atTop.1 (hs.eventually hUn)
    choose a ha using hev
    obtain ⟨j, hj⟩ := hcof a
    have : s j ∈ ({p} : Set X) := by
      rw [hU]; exact mem_iInter.2 fun n => ha n j (le_of_lt (hj n))
    rw [← mem_singleton_iff.1 this]
    exact hsA j

end PiBase
