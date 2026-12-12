module

public import Mathlib
public import PiBase.Properties.WSpace

/-!
# Lemmas about $W$-spaces (Gruenhage's game)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Auxiliary for `exists_seq_eq_fin`: the histories of the play. -/
def seqHistory {X : Type*} (c : (n : ℕ) → (Fin n → X) → X) : (n : ℕ) → Fin n → X
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (seqHistory c n) (c n (seqHistory c n))

/-- Given a rule `c` that chooses the `n`-th term of a sequence from the first `n` terms, there
is a sequence following that rule. -/
theorem exists_seq_eq_fin {X : Type*} (c : (n : ℕ) → (Fin n → X) → X) :
    ∃ y : ℕ → X, ∀ n, y n = c n (fun i ↦ y i) := by
  set y : ℕ → X := fun n ↦ c n (seqHistory c n)
  have key : ∀ n, (fun i : Fin n ↦ y i) = seqHistory c n := by
    intro n
    induction n with
    | zero => funext i; exact i.elim0
    | succ n ih =>
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [seqHistory, y]
      · simp only [seqHistory, Fin.snoc_castSucc, Fin.val_castSucc]
        exact congrFun ih j
  exact ⟨y, fun n ↦ by rw [key]⟩

/-- Being a $W$-space is inherited by spaces inducing into a $W$-space. -/
theorem WSpace.of_isInducing {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [WSpace Y]
    {f : X → Y} (hf : IsInducing f) : WSpace X := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨σ, hσ, hwin⟩ := WSpace.exists_strategy (f x)
  refine ⟨fun n h ↦ f ⁻¹' σ n (f ∘ h), fun n h ↦ hf.continuous.continuousAt (hσ _ _),
    fun y hy ↦ ?_⟩
  rw [hf.tendsto_nhds_iff]
  exact hwin (f ∘ y) hy

/-- A first countable space is a $W$-space. -/
theorem WSpace.of_firstCountableTopology (X : Type*) [TopologicalSpace X]
    [FirstCountableTopology X] : WSpace X := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨u, hu⟩ := (𝓝 x).exists_antitone_basis
  exact ⟨fun n _ ↦ u n, fun n _ ↦ hu.mem n, fun y hy ↦ hu.tendsto hy⟩

end PiBase
