module

public import Mathlib
public import PiBase.Properties.SigmaConnectedSpace

/-!
# T000487: Countable ∧ $R_0$ ∧ ¬Indiscrete ⇒ ¬$\sigma$-connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable ∧ $R_0$ ∧ ¬Indiscrete ⇒ ¬$\sigma$-connected -/
@[pibase topology T000487]
theorem not_sigmaConnectedSpace_of_countable_of_r0Space_of_not_indiscreteTopology (X : Type*)
    [TopologicalSpace X] [Countable X] [R0Space X] (h : ¬IndiscreteTopology X) :
    ¬SigmaConnectedSpace X := by
  intro hσ
  obtain ⟨a, b, hab⟩ : ∃ a b : X, ¬Inseparable a b := by
    by_contra! h'
    exact h (IndiscreteTopology.of_forall_inseparable h')
  have : Nonempty X := ⟨a⟩
  obtain ⟨e, he⟩ := exists_surjective_nat X
  have hex : ∀ x : X, ∃ n, Inseparable (e n) x := fun x ↦ (he x).imp fun n hn ↦ by rw [hn]
  classical
  let F : ℕ → Set X := fun n ↦ if ∃ m < n, Inseparable (e m) (e n) then ∅ else closure {e n}
  have hmem : ∀ x n, x ∈ closure {e n} ↔ Inseparable (e n) x := fun x n ↦ by
    rw [← specializes_iff_mem_closure, specializes_iff_inseparable]
  have hFx : ∀ x, x ∈ F (Nat.find (hex x)) := fun x ↦ by
    have h₁ := Nat.find_spec (hex x)
    have h₂ : ¬∃ m < Nat.find (hex x), Inseparable (e m) (e (Nat.find (hex x))) := by
      rintro ⟨m, hm, hm'⟩
      exact Nat.find_min (hex x) hm (hm'.trans h₁)
    simp only [F, h₂, ite_false]
    exact (hmem _ _).2 h₁
  have hsub := hσ.subsingleton F (fun n ↦ by simp only [F]; split_ifs <;> simp)
    (fun i j hij ↦ ?_) (eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨_, hFx x⟩)
  · have := hsub ⟨a, hFx a⟩ ⟨b, hFx b⟩
    exact hab ((Nat.find_spec (hex a)).symm.trans (this ▸ Nat.find_spec (hex b)))
  · wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    simp only [F]
    split_ifs <;> try simp
    rename_i h₂
    refine Set.disjoint_left.2 fun z hzi hzj ↦ h₂ ⟨i, hlt, ?_⟩
    exact ((hmem _ _).1 hzi).trans ((hmem _ _).1 hzj).symm


end PiBase
