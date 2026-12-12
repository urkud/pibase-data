module

public import Mathlib
public import PiBase.Properties.CountablyManySelfMaps

/-!
# T000301: Countably-many continuous self-maps ∧ Alexandrov ⇒ Finite

Continuous self-maps of an Alexandrov space are the maps monotone for the specialization
preorder. An infinite preorder has `2 ^ ℵ₀` monotone self-maps: by the infinite Erdős–Szekeres
theorem (applied twice) it contains an infinite set of pairwise equivalent points, an infinite
antichain, or a strictly monotone sequence, and each case gives an injection from `Set ℕ`.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

section Preorder

variable {X : Type*} (r : X → X → Prop) (hrefl : ∀ x, r x x)
  (htrans : ∀ x y z, r x y → r y z → r x z)

include hrefl htrans

/-- Monotone maps from a strictly increasing sequence. -/
private lemma monotoneMaps_of_chain (c : ℕ → X)
    (hc : ∀ m n, m < n → r (c m) (c n) ∧ ¬r (c n) (c m)) :
    ∃ F : Set ℕ → X → X, Function.Injective F ∧ ∀ T x y, r x y → r (F T x) (F T y) := by
  classical
  have hcle : ∀ a b, a ≤ b → r (c a) (c b) := fun a b h ↦ by
    rcases h.eq_or_lt with rfl | h
    · exact hrefl _
    · exact (hc a b h).1
  have hcinj : Function.Injective c := by
    intro a b h
    by_contra hab
    rcases lt_or_gt_of_ne hab with h' | h'
    · exact (hc a b h').2 (h ▸ hrefl _)
    · exact (hc b a h').2 (h ▸ hrefl _)
  let F : Set ℕ → X → X := fun T x ↦
    if h : ∃ n, ¬r (c n) x then c (2 * Nat.find h + if Nat.find h - 1 ∈ T then 1 else 0) else x
  refine ⟨F, fun T T' hTT' ↦ ?_, fun T x y hxy ↦ ?_⟩
  · ext m
    have hm : ∃ n, ¬r (c n) (c m) := ⟨m + 1, (hc m (m + 1) (by omega)).2⟩
    have hfind : Nat.find hm = m + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨(hc m (m + 1) (by omega)).2, fun n hn ↦ not_not.2 (hcle n m (by omega))⟩
    have := congrFun hTT' (c m)
    simp only [F, dite_eq_left hm, hfind, Nat.add_sub_cancel] at this
    have := hcinj this
    by_cases h1 : m ∈ T <;> by_cases h2 : m ∈ T' <;> simp [h1, h2] at this ⊢
  · by_cases hy : ∃ n, ¬r (c n) y
    · have hx : ∃ n, ¬r (c n) x := by
        obtain ⟨n, hn⟩ := hy
        exact ⟨n, fun h ↦ hn (htrans _ _ _ h hxy)⟩
      have hle : Nat.find hx ≤ Nat.find hy :=
        Nat.find_mono fun n hn h ↦ hn (htrans _ _ _ h hxy)
      simp only [F, dite_eq_left hx, dite_eq_left hy]
      rcases hle.eq_or_lt with h | h
      · rw [h]; exact hrefl _
      · apply hcle
        split_ifs <;> omega
    · push Not at hy
      simp only [F, dite_eq_right (show ¬∃ n, ¬r (c n) y by push Not; exact hy)]
      split_ifs <;> first | exact hy _ | exact hxy

/-- Monotone maps from an infinite set of pairwise equivalent points. -/
private lemma monotoneMaps_of_equiv (c : ℕ → X) (hcinj : Function.Injective c)
    (hc : ∀ m n, r (c m) (c n)) :
    ∃ F : Set ℕ → X → X, Function.Injective F ∧ ∀ T x y, r x y → r (F T x) (F T y) := by
  classical
  let F : Set ℕ → X → X := fun T x ↦
    if x ∈ c '' T then c 0 else if x ∈ range c then c 1 else x
  have hrel : ∀ T x, r x (F T x) ∧ r (F T x) x := by
    intro T x
    simp only [F]
    split_ifs with h1 h2
    · obtain ⟨m, -, rfl⟩ := h1; exact ⟨hc _ _, hc _ _⟩
    · obtain ⟨m, rfl⟩ := h2; exact ⟨hc _ _, hc _ _⟩
    · exact ⟨hrefl _, hrefl _⟩
  refine ⟨F, fun T T' hTT' ↦ ?_, fun T x y hxy ↦
    htrans _ _ _ (hrel T x).2 (htrans _ _ _ hxy (hrel T y).1)⟩
  ext m
  have := congrFun hTT' (c m)
  have h01 : c 0 ≠ c 1 := fun h ↦ absurd (hcinj h) (by omega)
  simp only [F, hcinj.mem_set_image, mem_range_self, ite_true] at this
  by_cases h1 : m ∈ T <;> by_cases h2 : m ∈ T' <;> simp [h1, h2] at this ⊢
  · exact h01 this
  · exact h01 this.symm

/-- Monotone maps from an infinite antichain. -/
private lemma monotoneMaps_of_antichain (c : ℕ → X) (hcinj : Function.Injective c)
    (hc : ∀ m n, m ≠ n → ¬r (c m) (c n)) :
    ∃ F : Set ℕ → X → X, Function.Injective F ∧ ∀ T x y, r x y → r (F T x) (F T y) := by
  classical
  by_cases hpq : ∃ p q, p ≠ q ∧ r p q
  · obtain ⟨p, q, hpq, hr⟩ := hpq
    let F : Set ℕ → X → X := fun T x ↦ if ∃ t ∈ T, r (c t) x then q else p
    refine ⟨F, fun T T' hTT' ↦ ?_, fun T x y hxy ↦ ?_⟩
    · have key : ∀ (T : Set ℕ) m, (∃ t ∈ T, r (c t) (c m)) ↔ m ∈ T := fun T m ↦
        ⟨fun ⟨t, ht, h⟩ ↦ by
          by_contra hne
          exact hc t m (fun h' ↦ hne (h' ▸ ht)) h, fun h ↦ ⟨m, h, hrefl _⟩⟩
      ext m
      have := congrFun hTT' (c m)
      simp only [F, key] at this
      by_cases h1 : m ∈ T <;> by_cases h2 : m ∈ T' <;> simp [h1, h2] at this ⊢
      · exact hpq this.symm
      · exact hpq this
    · simp only [F]
      split_ifs with h1 h2 h2
      · exact hrefl _
      · obtain ⟨t, ht, h⟩ := h1
        exact absurd ⟨t, ht, htrans _ _ _ h hxy⟩ h2
      · exact hr
      · exact hrefl _
  · push Not at hpq
    have heq : ∀ x y, r x y → x = y := fun x y h ↦ by
      by_contra hne; exact hpq x y hne h
    let F : Set ℕ → X → X := fun T x ↦ if x ∈ c '' T then c 0 else c 1
    refine ⟨F, fun T T' hTT' ↦ ?_, fun T x y hxy ↦ heq x y hxy ▸ hrefl _⟩
    ext m
    have := congrFun hTT' (c m)
    have h01 : c 0 ≠ c 1 := fun h ↦ absurd (hcinj h) (by omega)
    simp only [F, hcinj.mem_set_image] at this
    by_cases h1 : m ∈ T <;> by_cases h2 : m ∈ T' <;> simp [h1, h2] at this ⊢
    · exact h01 this
    · exact h01 this.symm

/-- An infinite preorder has at least `2 ^ ℵ₀` monotone self-maps. -/
private lemma monotoneMaps_of_infinite [Infinite X] :
    ∃ F : Set ℕ → X → X, Function.Injective F ∧ ∀ T x y, r x y → r (F T x) (F T y) := by
  let u := Infinite.natEmbedding X
  have : IsTrans X r := ⟨htrans⟩
  have : IsTrans X (flip r) := ⟨fun a b c h h' ↦ htrans _ _ _ h' h⟩
  have hflip : ∀ x, flip r x x := hrefl
  have htflip : ∀ x y z, flip r x y → flip r y z → flip r x z :=
    fun a b c h h' ↦ htrans _ _ _ h' h
  obtain ⟨g₁, h₁ | h₁⟩ := exists_increasing_or_nonincreasing_subseq r (fun n ↦ u n)
  · obtain ⟨g₂, h₂ | h₂⟩ :=
      exists_increasing_or_nonincreasing_subseq (flip r) (fun n ↦ u (g₁ n))
    · refine monotoneMaps_of_equiv r hrefl htrans (fun n ↦ u (g₁ (g₂ n)))
        (u.injective.comp (g₁.injective.comp g₂.injective)) fun m n ↦ ?_
      rcases lt_trichotomy m n with h | rfl | h
      · exact h₁ _ _ (g₂.lt_iff_lt.2 h)
      · exact hrefl _
      · exact h₂ _ _ h
    · exact monotoneMaps_of_chain r hrefl htrans (fun n ↦ u (g₁ (g₂ n)))
        fun m n h ↦ ⟨h₁ _ _ (g₂.lt_iff_lt.2 h), h₂ m n h⟩
  · obtain ⟨g₂, h₂ | h₂⟩ :=
      exists_increasing_or_nonincreasing_subseq (flip r) (fun n ↦ u (g₁ n))
    · obtain ⟨F, hF, hFm⟩ := monotoneMaps_of_chain (flip r) hflip htflip
        (fun n ↦ u (g₁ (g₂ n))) fun m n h ↦ ⟨h₂ m n h, h₁ _ _ (g₂.lt_iff_lt.2 h)⟩
      exact ⟨F, hF, fun T x y hxy ↦ hFm T y x hxy⟩
    · refine monotoneMaps_of_antichain r hrefl htrans (fun n ↦ u (g₁ (g₂ n)))
        (u.injective.comp (g₁.injective.comp g₂.injective)) fun m n hmn ↦ ?_
      rcases lt_or_gt_of_ne hmn with h | h
      · exact h₁ _ _ (g₂.lt_iff_lt.2 h)
      · exact h₂ _ _ h

end Preorder

/-- Countably-many continuous self-maps ∧ Alexandrov ⇒ Finite -/
@[pibase topology T000301]
theorem finite_of_countablyManySelfMaps_of_alexandrovDiscrete (X : Type*) [TopologicalSpace X]
    [CountablyManySelfMaps X] [AlexandrovDiscrete X] :
    Finite X := by
  by_contra hfin
  have : Infinite X := not_finite_iff_infinite.1 hfin
  obtain ⟨F, hF, hFm⟩ := monotoneMaps_of_infinite (fun x y : X ↦ x ⤳ y)
    (fun _ ↦ specializes_rfl) (fun _ _ _ h h' ↦ h.trans h')
  let G : Set ℕ → C(X, X) := fun T ↦ ⟨F T, continuous_def.2 fun s hs ↦
    isOpen_iff_forall_specializes.2 fun x y hxy hy ↦ (hFm T x y hxy).mem_open hs hy⟩
  have hG : Function.Injective G := fun T T' h ↦ hF (congrArg (fun f : C(X, X) ↦ (f : X → X)) h)
  have := CountablyManySelfMaps.countable (X := X)
  have : Countable (Set ℕ) := hG.countable
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Set ℕ)
  exact Function.cantor_injective f hf

end PiBase
