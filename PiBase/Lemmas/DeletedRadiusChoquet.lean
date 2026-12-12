module

public import Mathlib
public import PiBase.Lemmas.DeletedRadius
public import PiBase.Properties.StronglyChoquetSpace

/-!
# `DeletedRadius` is strongly Choquet
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DeletedRadius

/-- A closed ball around a point of `disc c ρ` other than `c` lies in the Euclidean interior. -/
lemma exists_closedBall_subset_interior_disc {c p : ℝ × ℝ} {ρ : ℝ} (hp : p ∈ disc c ρ)
    (hpc : p ≠ c) : ∃ ε > 0, Metric.closedBall p ε ⊆ interior (disc c ρ) := by
  have hK : IsClosed {q : ℝ × ℝ | q.2 = c.2 ∧ c.1 ≤ q.1} :=
    (isClosed_eq continuous_snd continuous_const).inter
      (isClosed_le continuous_const continuous_fst)
  have hO : IsOpen (ball c ρ ∩ {q : ℝ × ℝ | q.2 = c.2 ∧ c.1 ≤ q.1}ᶜ) :=
    (isOpen_ball c ρ).inter hK.isOpen_compl
  have hpO : p ∈ ball c ρ ∩ {q : ℝ × ℝ | q.2 = c.2 ∧ c.1 ≤ q.1}ᶜ := by
    refine ⟨hp.1, fun ⟨h1, h2⟩ ↦ ?_⟩
    rcases h2.eq_or_lt with h2 | h2
    · exact hpc (Prod.ext h2.symm h1)
    · exact hp.2 ⟨h1, h2⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hO p hpO
  refine ⟨ε / 2, half_pos hε, ?_⟩
  have hOsub : ball c ρ ∩ {q : ℝ × ℝ | q.2 = c.2 ∧ c.1 ≤ q.1}ᶜ ⊆ interior (disc c ρ) := by
    refine interior_maximal ?_ hO
    rintro q ⟨h1, h2⟩
    exact ⟨h1, fun h ↦ h2 ⟨h.1, h.2.le⟩⟩
  exact fun q hq ↦ hOsub (hsub (Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hq)
    (half_lt_self hε))))

open Classical in
/-- The radius chosen by the strategy. -/
noncomputable def stepρ (p : ℝ × ℝ) (U : Set (ℝ × ℝ)) (c : ℝ × ℝ) (ρc : ℝ) : ℝ :=
  if h : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ disc p ρ ⊆ U ∧
      (p ∈ disc c ρc → p ≠ c → Metric.closedBall p ρ ⊆ interior (disc c ρc)) then h.choose
  else 1

lemma stepρ_spec {p : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen[tt] U) (hp : p ∈ U) (c : ℝ × ℝ)
    (ρc : ℝ) :
    0 < stepρ p U c ρc ∧ stepρ p U c ρc ≤ 1 ∧ disc p (stepρ p U c ρc) ⊆ U ∧
      (p ∈ disc c ρc → p ≠ c →
        Metric.closedBall p (stepρ p U c ρc) ⊆ interior (disc c ρc)) := by
  have hex : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ disc p ρ ⊆ U ∧
      (p ∈ disc c ρc → p ≠ c → Metric.closedBall p ρ ⊆ interior (disc c ρc)) := by
    obtain ⟨ε0, hε0, h0⟩ := (hasBasis_nhds p).mem_iff.1 (@IsOpen.mem_nhds _ tt _ _ hU hp)
    by_cases h : p ∈ disc c ρc ∧ p ≠ c
    · obtain ⟨ε1, hε1, h1⟩ := exists_closedBall_subset_interior_disc h.1 h.2
      refine ⟨min (min ε0 ε1) 1, lt_min (lt_min hε0 hε1) one_pos, min_le_right _ _, ?_, ?_⟩
      · exact (disc_mono (lt_min (lt_min hε0 hε1) one_pos).le
          ((min_le_left _ _).trans (min_le_left _ _))).trans h0
      · intro _ _
        exact (Metric.closedBall_subset_closedBall
          ((min_le_left _ _).trans (min_le_right _ _))).trans h1
    · refine ⟨min ε0 1, lt_min hε0 one_pos, min_le_right _ _, ?_, ?_⟩
      · exact (disc_mono (lt_min hε0 one_pos).le (min_le_left _ _)).trans h0
      · intro h1 h2
        exact absurd ⟨h1, h2⟩ h
  unfold stepρ
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

/-- The strategy's state (center and radius) after round `k`, as a function of the moves of
the first player. -/
noncomputable def state (m : ℕ → DeletedRadius × Set DeletedRadius) : ℕ → (ℝ × ℝ) × ℝ
  | 0 => (ofT (m 0).1, stepρ (ofT (m 0).1) (toT ⁻¹' (m 0).2) (ofT (m 0).1) 1)
  | k + 1 => (ofT (m (k + 1)).1, stepρ (ofT (m (k + 1)).1) (toT ⁻¹' (m (k + 1)).2)
      (state m k).1 (state m k).2)

lemma state_congr {m m' : ℕ → DeletedRadius × Set DeletedRadius} {k : ℕ}
    (h : ∀ i ≤ k, m i = m' i) : state m k = state m' k := by
  induction k with
  | zero => simp [state, h 0 le_rfl]
  | succ k ih =>
    simp only [state, h (k + 1) le_rfl, ih fun i hi ↦ h i (hi.trans (Nat.le_succ k))]

/-- The extension of a finite sequence of moves to an infinite one. -/
noncomputable def ext (n : ℕ) (h : Fin (n + 1) → DeletedRadius × Set DeletedRadius) :
    ℕ → DeletedRadius × Set DeletedRadius :=
  fun i ↦ if hi : i < n + 1 then h ⟨i, hi⟩ else (toT (0, 0), ∅)

/-- The strategy of the second player. -/
noncomputable def strat (n : ℕ) (h : Fin (n + 1) → DeletedRadius × Set DeletedRadius) :
    Set DeletedRadius :=
  ofT ⁻¹' disc (state (ext n h) n).1 (state (ext n h) n).2

lemma ext_last (n : ℕ) (h : Fin (n + 1) → DeletedRadius × Set DeletedRadius) :
    ext n h n = h (Fin.last n) := by
  simp [ext, Fin.last]

lemma ext_restrict (m : ℕ → DeletedRadius × Set DeletedRadius) (n i : ℕ) (hi : i ≤ n) :
    ext n (fun j : Fin (n + 1) ↦ m j) i = m i := by
  simp [ext, Nat.lt_succ_of_le hi]

lemma state_fst (m : ℕ → DeletedRadius × Set DeletedRadius) (n : ℕ) :
    (state m n).1 = ofT (m n).1 := by
  cases n <;> rfl

lemma state_spec (m : ℕ → DeletedRadius × Set DeletedRadius) (n : ℕ) (ho : IsOpen (m n).2)
    (hx : (m n).1 ∈ (m n).2) :
    0 < (state m n).2 ∧ (state m n).2 ≤ 1 ∧
      disc (ofT (m n).1) (state m n).2 ⊆ toT ⁻¹' (m n).2 := by
  have hU : IsOpen[tt] (toT ⁻¹' (m n).2) := ho
  cases n with
  | zero =>
    have := stepρ_spec hU hx (ofT (m 0).1) 1
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  | succ k =>
    have := stepρ_spec hU hx (state m k).1 (state m k).2
    exact ⟨this.1, this.2.1, this.2.2.1⟩

lemma state_spec_succ (m : ℕ → DeletedRadius × Set DeletedRadius) (k : ℕ)
    (ho : IsOpen (m (k + 1)).2) (hx : (m (k + 1)).1 ∈ (m (k + 1)).2) :
    ofT (m (k + 1)).1 ∈ disc (state m k).1 (state m k).2 → ofT (m (k + 1)).1 ≠ (state m k).1 →
      Metric.closedBall (ofT (m (k + 1)).1) (state m (k + 1)).2 ⊆
        interior (disc (state m k).1 (state m k).2) := by
  have hU : IsOpen[tt] (toT ⁻¹' (m (k + 1)).2) := ho
  exact (stepρ_spec hU hx (state m k).1 (state m k).2).2.2.2

lemma strat_spec (n : ℕ) (h : Fin (n + 1) → DeletedRadius × Set DeletedRadius)
    (ho : IsOpen (h (Fin.last n)).2) (hx : (h (Fin.last n)).1 ∈ (h (Fin.last n)).2) :
    IsOpen (strat n h) ∧ (h (Fin.last n)).1 ∈ strat n h ∧ strat n h ⊆ (h (Fin.last n)).2 := by
  have e := ext_last n h
  obtain ⟨h1, h2, h3⟩ := state_spec (ext n h) n (e ▸ ho) (e ▸ hx)
  refine ⟨isOpen_ofT_preimage_iff.2 (isOpen_disc h1), ?_, ?_⟩
  · show ofT (h (Fin.last n)).1 ∈ disc (state (ext n h) n).1 (state (ext n h) n).2
    rw [state_fst, ext_last]
    exact mem_disc_self h1
  · intro x hx'
    have := h3 (by simpa [strat, state_fst, ext_last] using hx')
    simpa [ext_last] using this

lemma strat_eq (m : ℕ → DeletedRadius × Set DeletedRadius) (n : ℕ) :
    strat n (fun i : Fin (n + 1) ↦ m i) = ofT ⁻¹' disc (state m n).1 (state m n).2 := by
  have : state (ext n (fun i : Fin (n + 1) ↦ m i)) n = state m n :=
    state_congr fun i hi ↦ ext_restrict m n i hi
  simp only [strat, this]

lemma nonempty_iInter (m : ℕ → DeletedRadius × Set DeletedRadius)
    (hopen : ∀ n, IsOpen (m n).2 ∧ (m n).1 ∈ (m n).2)
    (hnest : ∀ n, (m (n + 1)).2 ⊆ strat n (fun i : Fin (n + 1) ↦ m i)) :
    (⋂ n, (m n).2).Nonempty := by
  set P : ℕ → ℝ × ℝ := fun n ↦ ofT (m n).1 with hP
  set R : ℕ → ℝ := fun n ↦ (state m n).2 with hR
  set V : ℕ → Set (ℝ × ℝ) := fun n ↦ disc (P n) (R n) with hV
  have hPs : ∀ n, (state m n).1 = P n := fun n ↦ state_fst m n
  have hspec := fun n ↦ state_spec m n (hopen n).1 (hopen n).2
  have hR0 : ∀ n, 0 < R n := fun n ↦ (hspec n).1
  have hVU : ∀ n, V n ⊆ toT ⁻¹' (m n).2 := fun n ↦ (hspec n).2.2
  have hstep : ∀ n, ∀ q, toT q ∈ (m (n + 1)).2 → q ∈ V n := by
    intro n q hq
    have := hnest n hq
    rw [strat_eq, hPs] at this
    exact this
  have hP1 : ∀ n, P (n + 1) ∈ V n := fun n ↦ hstep n _ (by simpa [hP] using (hopen (n + 1)).2)
  have hVn : ∀ n, V (n + 1) ⊆ V n := fun n q hq ↦ hstep n q (hVU (n + 1) hq)
  have hVanti : Antitone V := antitone_nat_of_succ_le hVn
  have hchg : ∀ n, P (n + 1) ≠ P n →
      Metric.closedBall (P (n + 1)) (R (n + 1)) ⊆ interior (V n) := by
    intro n hne
    have := state_spec_succ m n (hopen (n + 1)).1 (hopen (n + 1)).2
    simp only [hPs] at this
    exact this (hP1 n) hne
  have hVb : ∀ n, V n ⊆ Metric.closedBall (P n) (R n) := fun n q hq ↦
    Metric.mem_closedBall.2 (dist_lt_of_mem_disc (hR0 n) hq).le
  have hK : ∀ n, closure (V n) ⊆ Metric.closedBall (P n) (R n) := fun n ↦
    closure_minimal (hVb n) Metric.isClosed_closedBall
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ closure (V n)) (fun n ↦ closure_mono (hVn n))
    (fun n ↦ ⟨P n, subset_closure (mem_disc_self (hR0 n))⟩)
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hK 0))
    (fun _ ↦ isClosed_closure)
  rw [mem_iInter] at hz
  have hfin : ∃ w : ℝ × ℝ, ∀ k, w ∈ V k := by
    by_cases hA : ∀ N, ∃ n ≥ N, P (n + 1) ≠ P n
    · refine ⟨z, fun k ↦ ?_⟩
      obtain ⟨n, hn, hne⟩ := hA k
      have h1 := hK (n + 1) (hz (n + 1))
      exact hVanti hn (interior_subset (hchg n hne h1))
    · push Not at hA
      obtain ⟨N, hN⟩ := hA
      have hconst : ∀ n, N ≤ n → P n = P N := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => rfl
        | succ n hn ih => exact (hN n hn).trans ih
      refine ⟨P N, fun k ↦ ?_⟩
      rcases le_total k N with h | h
      · exact hVanti h (mem_disc_self (hR0 N))
      · rw [← hconst k h]
        exact mem_disc_self (hR0 k)
  obtain ⟨w, hw⟩ := hfin
  exact ⟨toT w, mem_iInter.2 fun k ↦ hVU k (hw k)⟩

end PiBase.DeletedRadius
