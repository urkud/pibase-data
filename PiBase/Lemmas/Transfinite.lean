module

public import Mathlib

/-!
# Transfinite sequences vs ordinary sequences

Lemmas used to compare radial/pseudoradial spaces with Fréchet–Urysohn/sequential spaces.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

universe u

/-- An ordinary sequence converging to `p` gives a transfinite sequence (indexed by a type in
any universe) with the same values converging to `p`. -/
lemma exists_transfinite_of_seq {X : Type*} [TopologicalSpace X] {u' : ℕ → X} {p : X}
    (h : Tendsto u' atTop (𝓝 p)) :
    ∃ (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (_ : NoMaxOrder ι) (_ : Nonempty ι)
      (s : ι → X), (∀ i, ∃ n, s i = u' n) ∧ Tendsto s atTop (𝓝 p) := by
  have : NoMaxOrder (ULift.{u} ℕ) := ⟨fun n ↦ ⟨⟨n.down + 1⟩, by
    change n.down < n.down + 1; omega⟩⟩
  have hd : Tendsto (ULift.down : ULift.{u} ℕ → ℕ) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ h) fun n ↦ ⟨⟨n⟩, le_rfl⟩
  exact ⟨ULift.{u} ℕ, inferInstance, inferInstance, this, inferInstance, u' ∘ ULift.down,
    fun i ↦ ⟨i.down, rfl⟩, h.comp hd⟩

/-- A transfinite sequence converging to `p` whose values are eventually in a countable set `C`
can be replaced by an ordinary sequence of its values in `C` converging to `p`. -/
lemma exists_seq_of_transfinite_of_countable {X : Type*} [TopologicalSpace X] {ι : Type*}
    [LinearOrder ι] [Nonempty ι] [NoMaxOrder ι] {s : ι → X} {p : X} {C : Set X}
    (hC : C.Countable) (hsC : ∀ᶠ i in atTop, s i ∈ C) (hs : Tendsto s atTop (𝓝 p)) :
    ∃ u : ℕ → X, (∀ n, u n ∈ C ∩ range s) ∧ Tendsto u atTop (𝓝 p) := by
  obtain ⟨i0, hi0⟩ := eventually_atTop.1 hsC
  by_cases h1 : ∃ a ∈ C, ∃ᶠ i in atTop, s i = a
  · obtain ⟨a, haC, ha⟩ := h1
    obtain ⟨i, rfl⟩ := ha.exists
    refine ⟨fun _ ↦ s i, fun _ ↦ ⟨haC, i, rfl⟩, tendsto_const_pure.mono_right ?_⟩
    intro U hU
    obtain ⟨j, hjU, hj⟩ := ((hs.eventually hU).and_frequently ha).exists
    exact mem_pure.2 (hj ▸ hjU)
  push Not at h1
  have h2 : ∀ a ∈ C, ∃ k, ∀ i ≥ k, s i ≠ a := fun a ha ↦ eventually_atTop.1 (h1 a ha)
  choose! b hb using h2
  have hT : ∀ j, ∃ c ∈ b '' C, j < c := by
    intro j
    by_contra! H
    obtain ⟨k, hk⟩ := exists_gt (max j i0)
    have hkC := hi0 k (le_max_right _ _ |>.trans hk.le)
    exact hb _ hkC k ((H _ (mem_image_of_mem b hkC)).trans (le_max_left _ _ |>.trans hk.le)) rfl
  obtain ⟨f, hf⟩ := (hC.image b).exists_eq_range
    (let ⟨c, hc, _⟩ := hT (Classical.arbitrary ι); ⟨c, hc⟩)
  let t : ℕ → ι := fun n ↦ i0 ⊔ partialSups f n
  have ht : Tendsto t atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone
      (fun m n h ↦ sup_le_sup_left ((partialSups f).monotone h) _) fun j ↦ ?_
    obtain ⟨c, hc, hjc⟩ := hT j
    rw [hf] at hc
    obtain ⟨m, rfl⟩ := hc
    exact ⟨m, hjc.le.trans ((le_partialSups f m).trans le_sup_right)⟩
  exact ⟨s ∘ t, fun n ↦ ⟨hi0 _ le_sup_left, t n, rfl⟩, hs.comp ht⟩


end PiBase
