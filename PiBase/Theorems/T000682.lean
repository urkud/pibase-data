module

public import Mathlib
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.HasGenericPoint

/-!
# T000682: Noetherian ∧ Has a generic point ∧ $T_0$ ⇒ Fixed point property
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Noetherian ∧ Has a generic point ∧ $T_0$ ⇒ Fixed point property -/
@[pibase topology T000682]
theorem fixedPointProperty_of_noetherianSpace_of_hasGenericPoint_of_t0Space (X : Type*)
    [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] [HasGenericPoint X] [T0Space X] :
    FixedPointProperty X := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨g, hg⟩ := HasGenericPoint.exists_genericPoint (X := X)
  have hgs : ∀ x, g ⤳ x := fun x ↦ specializes_iff_mem_closure.2 (by
    have : closure {g} = univ := hg.def
    rw [this]; trivial)
  let u : ℕ → X := fun n ↦ f^[n] g
  have hu : ∀ n, u n ⤳ u (n + 1) := by
    intro n
    induction n with
    | zero => exact hgs _
    | succ n ih =>
      simpa only [u, Function.iterate_succ_apply'] using ih.map f.continuous
  by_contra hno
  push Not at hno
  let c : ℕ → Closeds X := fun n ↦ ⟨closure {u n}, isClosed_closure⟩
  have hc : ∀ n, c (n + 1) < c n := by
    intro n
    refine lt_of_le_of_ne (specializes_iff_closure_subset.1 (hu n)) fun h ↦ ?_
    have h' : closure {u (n + 1)} = closure {u n} := congrArg (fun s : Closeds X ↦ (s : Set X)) h
    have : Inseparable (u n) (u (n + 1)) := by
      rw [inseparable_iff_closure_eq]; exact h'.symm
    exact hno (u n) (by
      have := this.eq
      simp only [u, Function.iterate_succ_apply'] at this
      exact this.symm)
  obtain ⟨n, hn⟩ := (wellFounded_lt (α := Closeds X)).not_rel_apply_succ c
  exact hn (hc n)

end PiBase
