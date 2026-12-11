module

public import Mathlib
public import PiBase.Properties.StronglyChoquetSpace

/-!
# T000135: Strongly Choquet ⇒ Baire
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

variable {X : Type*}

/-- A move of the first player in the strong Choquet game: a point of `s` (if any) and `s`. -/
private noncomputable def choquetMove (x₀ : X) (s : Set X) : X × Set X :=
  (open Classical in if h : s.Nonempty then h.some else x₀, s)

private lemma choquetMove_mem {x₀ : X} {s : Set X} (h : s.Nonempty) :
    (choquetMove x₀ s).1 ∈ (choquetMove x₀ s).2 := by
  simp [choquetMove, h, h.some_mem]

/-- The moves of the first player against the strategy `σ`, used to show that a strongly Choquet
space is Baire: in round `n` the first player plays (a point of) the intersection of the
previous move of the second player with `D n`. -/
private noncomputable def choquetPlay (σ : (n : ℕ) → (Fin (n + 1) → X × Set X) → Set X)
    (D : ℕ → Set X) (W : Set X) (x₀ : X) : ℕ → X × Set X
  | 0 => choquetMove x₀ (W ∩ D 0)
  | n + 1 => choquetMove x₀ (σ n (fun i ↦ choquetPlay σ D W x₀ i) ∩ D (n + 1))
decreasing_by exact i.isLt

/-- Strongly Choquet ⇒ Baire -/
@[pibase topology T000135]
theorem baireSpace_of_stronglyChoquetSpace (X : Type*) [TopologicalSpace X]
    [StronglyChoquetSpace X] :
    BaireSpace X := by
  refine ⟨fun f hfo hfd ↦ dense_iff_inter_open.2 fun W hW ⟨x₀, hx₀⟩ ↦ ?_⟩
  obtain ⟨σ, hσ, hwin⟩ := StronglyChoquetSpace.exists_strategy (X := X)
  set m := choquetPlay σ f W x₀ with hm_def
  have h0 : m 0 = choquetMove x₀ (W ∩ f 0) := by rw [hm_def, choquetPlay]
  have hs : ∀ n, m (n + 1) = choquetMove x₀ (σ n (fun i ↦ m i) ∩ f (n + 1)) := fun n ↦ by
    rw [hm_def, choquetPlay]
  have hm : ∀ n, IsOpen (m n).2 ∧ (m n).1 ∈ (m n).2 := by
    intro n
    induction n with
    | zero =>
      rw [h0]
      exact ⟨hW.inter (hfo 0), choquetMove_mem ((hfd 0).inter_open_nonempty W hW ⟨x₀, hx₀⟩)⟩
    | succ n ih =>
      obtain ⟨h1, h2, -⟩ := hσ n (fun i ↦ m i) ih.1 ih.2
      rw [hs]
      exact ⟨h1.inter (hfo _), choquetMove_mem ((hfd _).inter_open_nonempty _ h1 ⟨_, h2⟩)⟩
  obtain ⟨y, hy⟩ := hwin m hm fun n ↦ by rw [hs]; exact inter_subset_left
  rw [mem_iInter] at hy
  have hD : ∀ n, (m n).2 ⊆ f n := by
    rintro (_ | n)
    · rw [h0]; exact inter_subset_right
    · rw [hs]; exact inter_subset_right
  refine ⟨y, ?_, mem_iInter.2 fun n ↦ hD n (hy n)⟩
  have := hy 0
  rw [h0] at this
  exact this.1

end PiBase
