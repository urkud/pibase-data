module

public import Mathlib
public import PiBase.Properties.MarkovRothbergerSpace

/-!
# T000363: $T_1$ ∧ Markov Rothberger ⇒ Countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_1$ ∧ Markov Rothberger ⇒ Countable -/
@[pibase topology T000363]
theorem countable_of_t1Space_of_markovRothbergerSpace (X : Type*) [TopologicalSpace X] [T1Space X]
    [MarkovRothbergerSpace X] :
    Countable X := by
  obtain ⟨σ, hσ, hw⟩ := MarkovRothbergerSpace.winning (X := X)
  let C : X → X → Set (Set X) := fun p z ↦ {{p}ᶜ, {z}ᶜ}
  let A : ℕ → Set X := fun n ↦ {p | ∀ z, z ≠ p → σ n (C p z) = {{z}ᶜ}}
  have hA : ∀ n, (A n).Subsingleton := by
    intro n p hp q hq
    by_contra hpq
    have h1 := hp q (Ne.symm hpq)
    have h2 := hq p hpq
    have hC : C p q = C q p := pair_comm _ _
    rw [hC, h2, singleton_eq_singleton_iff, compl_inj_iff, singleton_eq_singleton_iff] at h1
    exact hpq h1
  by_contra hX
  obtain ⟨p, hp⟩ : ∃ p, ∀ n, p ∉ A n := by
    by_contra! h
    refine hX (countable_univ_iff.1 ((countable_iUnion fun n ↦ (hA n).countable).mono ?_))
    intro x _
    obtain ⟨n, hn⟩ := h x
    exact mem_iUnion.2 ⟨n, hn⟩
  have hz : ∀ n, ∃ z, z ≠ p ∧ σ n (C p z) ≠ {{z}ᶜ} := fun n ↦ by
    simpa [A] using hp n
  choose z hzp hz using hz
  have hcov : ∀ n, IsOpenSetCover (C p (z n)) := fun n ↦ by
    refine ⟨?_, eq_univ_of_forall fun x ↦ ?_⟩
    · rintro U (rfl | rfl) <;> exact isOpen_compl_singleton
    · by_cases hx : x = p
      · subst hx
        exact mem_sUnion.2 ⟨{z n}ᶜ, by simp [C], by simpa using (hzp n).symm⟩
      · exact mem_sUnion.2 ⟨{p}ᶜ, by simp [C], hx⟩
  have := (hw (fun n ↦ C p (z n)) hcov).2
  obtain ⟨V, hV, hpV⟩ := mem_sUnion.1 (this ▸ mem_univ p)
  obtain ⟨n, hn⟩ := mem_iUnion.1 hV
  rcases (hσ n _).1 hn with rfl | rfl
  · exact hpV rfl
  · exact hz n ((hσ n _).2.eq_singleton_of_mem hn)

end PiBase
