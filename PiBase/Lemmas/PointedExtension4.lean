module

public import Mathlib
public import PiBase.Lemmas.PointedExtension
public import PiBase.Lemmas.Network
public import PiBase.Properties.DevelopableSpace
public import PiBase.Properties.HasSigmaLocallyFiniteKNetwork

/-!
# Generic traits of the pointed extensions of `ℝ`, part 4
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

namespace PtReal

variable {D : Set ℝ}

lemma developableSpace (f : ℕ → ℝ) (hf : range f = D) : DevelopableSpace (PtReal D) := by
  let F : ℕ → Set ℝ := fun n ↦ f '' Iic n
  have hF : ∀ n, (F n).Finite := fun n ↦ (finite_Iic n).image _
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n ↦ by positivity
  let Un : ℕ → ℝ → Set ℝ := fun n y ↦ {y} ∪ ((Metric.ball y (δ n) ∩ D) \ F n)
  let 𝒰 : ℕ → Set (Set (PtReal D)) := fun n ↦ range fun y : ℝ ↦ r ⁻¹' Un n y
  have hopen : ∀ n y, IsOpen (r ⁻¹' Un n y : Set (PtReal D)) := by
    intro n y
    rw [isOpen_iff']
    intro p hp
    have hFc : IsClosed (F n \ {r p}) := (hF n).sdiff.isClosed
    have hpV : r p ∈ Metric.ball y (δ n) \ (F n \ {r p}) := by
      rcases hp with h | ⟨⟨h1, _⟩, h3⟩
      · have : r p = y := h
        exact ⟨by rw [this]; exact Metric.mem_ball_self (hδ n), fun h' ↦ h'.2 rfl⟩
      · exact ⟨h1, fun h' ↦ h3 h'.1⟩
    refine ⟨_, Metric.isOpen_ball.sdiff hFc, hpV, ?_⟩
    rintro z ⟨⟨hz1, hz2⟩, hz3⟩
    by_cases hzF : r z ∈ F n
    · have : r z = r p := by
        by_contra hne
        exact hz2 ⟨hzF, hne⟩
      rw [r_injective this]
      exact hp
    · exact .inr ⟨⟨hz1, hz3⟩, hzF⟩
  have hmem : ∀ n y, y ∈ Un n y := fun n y ↦ .inl rfl
  refine ⟨⟨𝒰, fun n ↦ ⟨?_, ?_⟩, fun x ↦ ⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩⟩⟩
  · rintro _ ⟨y, rfl⟩
    exact hopen n y
  · refine eq_univ_of_forall fun p ↦ ?_
    exact ⟨_, ⟨r p, rfl⟩, hmem n (r p)⟩
  · obtain ⟨hxs, V, hV, hxV, hVs⟩ := mem_nhds_iff'.1 hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hxV
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hε
    obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, r x ∈ D → ∀ n ≥ n₂, r x ∈ F n := by
      by_cases hx : r x ∈ D
      · have hx : r x ∈ range f := by rw [hf]; exact hx
        obtain ⟨j, hj⟩ := hx
        exact ⟨j, fun _ n hn ↦ ⟨j, hn, hj⟩⟩
      · exact ⟨0, fun h ↦ absurd h hx⟩
    refine ⟨max n₁ n₂, trivial, ?_⟩
    rintro z ⟨_, ⟨⟨y, rfl⟩, hxy⟩, hzy⟩
    have hδle : δ (max n₁ n₂) < ε :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1)) hn₁
    rcases hxy with h | ⟨⟨hb, hD⟩, hnF⟩
    · have hxy : r x = y := h
      rcases hzy with h' | ⟨⟨hb', hD'⟩, -⟩
      · have : r z = y := h'
        rw [r_injective (this.trans hxy.symm)]; exact hxs
      · refine hVs ⟨hball ?_, hD'⟩
        rw [hxy]
        exact Metric.ball_subset_ball hδle.le hb'
    · exact absurd (hn₂ hD _ (le_max_right _ _)) hnF
  · rintro ⟨n, -, hn⟩
    have h1 : pointStar x (𝒰 n) ∈ 𝓝 x := mem_of_superset ((hopen n (r x)).mem_nhds (hmem n (r x)))
      (fun z hz ↦ ⟨_, ⟨⟨r x, rfl⟩, hmem n (r x)⟩, hz⟩)
    exact mem_of_superset h1 hn

lemma hasSigmaLocallyFiniteKNetwork :
    HasSigmaLocallyFiniteKNetwork (PtReal D) := by
  let S₁ : Set (Set (PtReal D)) := {S | ∃ a : PtReal D, r a ∉ D ∧ S = {a}}
  let S₂ : Set (Set (PtReal D)) := range fun p : ℚ × ℚ ↦ r ⁻¹' (Ioo (p.1 : ℝ) p.2 ∩ D)
  have hS₂ : S₂.Countable := countable_range _
  refine ⟨S₁ ∪ S₂, ?_, ?_⟩
  · intro K U hK hU hKU
    have hex : ∀ p : PtReal D, p ∈ U → ∃ a b : ℚ, r p ∈ Ioo (a : ℝ) b ∧
        r ⁻¹' (Ioo (a : ℝ) b ∩ D) ⊆ U := by
      intro p hp
      obtain ⟨V, hV, hpV, hVU⟩ := exists_isOpen_of_mem_isOpen hU hp
      obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hV.mem_nhds hpV)
      obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn hlu.1
      obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn hlu.2
      refine ⟨a, b, ⟨ha₂, hb₁⟩, fun y hy ↦ hVU ⟨?_, hy.2⟩⟩
      exact hsub ⟨ha₁.trans hy.1.1, hy.1.2.trans hb₂⟩
    choose! a b hab hU' using hex
    obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover
      (fun p ↦ {q : PtReal D | r q = r p ∨ (r q ∈ Ioo (a p : ℝ) (b p) ∧ r q ∈ D)})
      (fun p hp ↦ (isOpen_basic _ isOpen_Ioo (hab p (hKU hp))).mem_nhds (.inl rfl))
    refine ⟨(fun p ↦ r ⁻¹' (Ioo (a p : ℝ) (b p) ∩ D)) '' (t : Set (PtReal D)) ∪
      (fun p ↦ ({p} : Set (PtReal D))) '' {p | p ∈ t ∧ r p ∉ D}, ?_, ?_, ?_, ?_⟩
    · rintro _ (⟨p, -, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact .inr ⟨(a p, b p), rfl⟩
      · exact .inl ⟨p, hp.2, rfl⟩
    · exact (t.finite_toSet.image _).union ((t.finite_toSet.subset
        (show {p | p ∈ t ∧ r p ∉ D} ⊆ (t : Set (PtReal D)) from fun p hp ↦ hp.1)).image _)
    · intro x hx
      obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.1 (ht hx)
      rcases hxp with h | h
      · by_cases hpD : r p ∈ D
        · refine ⟨_, .inl ⟨p, hpt, rfl⟩, ?_⟩
          rw [r_injective h]
          exact ⟨hab p (hKU (htK p hpt)), hpD⟩
        · refine ⟨_, .inr ⟨p, ⟨hpt, hpD⟩, rfl⟩, ?_⟩
          rw [r_injective h]; rfl
      · exact ⟨_, .inl ⟨p, hpt, rfl⟩, h⟩
    · rintro y ⟨_, (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩), hy⟩
      · exact hU' p (hKU (htK p hp)) hy
      · rw [show y = p from hy]
        exact hKU (htK p hp.1)
  · obtain ⟨𝒲, h𝒲, h𝒲f⟩ := isSigma_isLocallyFiniteFamily_of_countable hS₂
    refine ⟨fun n ↦ Nat.casesOn n S₁ fun k ↦ 𝒲 k, ?_, ?_⟩
    · ext S
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro (h | h)
        · exact ⟨0, h⟩
        · rw [h𝒲, mem_iUnion] at h
          obtain ⟨k, hk⟩ := h
          exact ⟨k + 1, hk⟩
      · rintro ⟨n, hn⟩
        cases n with
        | zero => exact .inl hn
        | succ k =>
          right
          rw [h𝒲, mem_iUnion]
          exact ⟨k, hn⟩
    · intro n
      cases n with
      | zero =>
        intro p
        refine ⟨{q : PtReal D | r q = r p ∨ (r q ∈ univ ∧ r q ∈ D)},
          (isOpen_basic _ isOpen_univ trivial).mem_nhds (.inl rfl), ?_⟩
        refine Set.Subsingleton.finite ?_
        have key : ∀ i : S₁, (i.1 ∩ {q : PtReal D | r q = r p ∨ (r q ∈ univ ∧ r q ∈ D)}).Nonempty →
            i.1 = {p} := by
          intro i ⟨z, hz1, hz2⟩
          obtain ⟨a, ha, hS⟩ := i.2
          have hza : z = a := by rw [hS] at hz1; exact hz1
          rw [hS]
          subst hza
          rcases hz2 with h | h
          · rw [r_injective h]
          · exact absurd h.2 ha
        intro i hi j hj
        exact Subtype.ext ((key i hi).trans (key j hj).symm)
      | succ k => exact h𝒲f k

end PtReal

end PiBase
