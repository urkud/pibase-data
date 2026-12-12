module

public import Mathlib
public import PiBase.Properties.HasGDeltaDiagonal

/-!
# T000718: Countable ∧ $T_1$ ⇒ Has a $G_\delta$-diagonal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable ∧ $T_1$ ⇒ Has a $G_\delta$-diagonal -/
@[pibase topology T000718]
theorem hasGDeltaDiagonal_of_countable_of_t1Space (X : Type*) [TopologicalSpace X] [Countable X]
    [T1Space X] :
    HasGDeltaDiagonal X := by
  refine ⟨?_⟩
  refine ⟨(fun p : X × X => {p}ᶜ) '' {p | p.1 ≠ p.2}, ?_, ?_, ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    exact isClosed_singleton.isOpen_compl
  · exact (Set.to_countable _).image _
  · ext ⟨a, b⟩
    simp only [Set.mem_sInter, Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp]
    constructor
    · intro hab _ p hp hp2; subst hp2
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Prod.ext_iff]
      rintro ⟨h1, h2⟩
      exact hp (by rw [← h1, ← h2]; exact hab)
    · intro h
      by_contra hab
      exact h _ (a, b) hab rfl rfl

end PiBase
