module

public import Mathlib
public import PiBase.Lemmas.PointedExtension

/-!
# Homogeneity of the pointed extensions of `ℝ`

Cantor's back-and-forth gives increasing homeomorphisms of `ℝ` mapping a countable dense set
onto another one, with a prescribed point correspondence.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

section Order

variable {S : Set ℝ}

lemma densely_ordered_of_dense (hS : Dense S) : DenselyOrdered S :=
  ⟨fun x y hxy ↦ by
    obtain ⟨z, hz, hz'⟩ := hS.exists_between (show (x : ℝ) < y from hxy)
    exact ⟨⟨z, hz⟩, hz'⟩⟩

lemma noMaxOrder_of_dense (hS : Dense S) : NoMaxOrder S :=
  ⟨fun x ↦ by
    obtain ⟨z, hz, hz'⟩ := hS.exists_between (show (x : ℝ) < x + 1 by linarith)
    exact ⟨⟨z, hz⟩, hz'.1⟩⟩

lemma noMinOrder_of_dense (hS : Dense S) : NoMinOrder S :=
  ⟨fun x ↦ by
    obtain ⟨z, hz, hz'⟩ := hS.exists_between (show (x : ℝ) - 1 < x by linarith)
    exact ⟨⟨z, hz⟩, hz'.2⟩⟩

lemma nonempty_orderIso_rat (hS : Dense S) (hc : S.Countable) : Nonempty (S ≃o ℚ) := by
  have := densely_ordered_of_dense hS
  have := noMaxOrder_of_dense hS
  have := noMinOrder_of_dense hS
  have := hc.to_subtype
  have : Nonempty S := hS.nonempty.to_subtype
  exact Order.iso_of_countable_dense S ℚ

/-- A strictly increasing extension of an order isomorphism between dense subsets of `ℝ`. -/
lemma exists_homeo_extend {S T : Set ℝ} (hS : Dense S) (hT : Dense T) (F : S ≃o T) :
    ∃ h : ℝ ≃ₜ ℝ, ∀ a : S, h a = (F a : ℝ) := by
  have hSu : ∀ x : ℝ, ∃ a ∈ S, x < a := fun x ↦ by
    obtain ⟨z, hz, hz'⟩ := hS.exists_between (show x < x + 1 by linarith)
    exact ⟨z, hz, hz'.1⟩
  have hSl : ∀ x : ℝ, ∃ a ∈ S, a < x := fun x ↦ by
    obtain ⟨z, hz, hz'⟩ := hS.exists_between (show x - 1 < x by linarith)
    exact ⟨z, hz, hz'.2⟩
  let G : ℝ → Set ℝ := fun x ↦ (fun y : S ↦ ((F y : T) : ℝ)) '' {y : S | (y : ℝ) ≤ x}
  have hGne : ∀ x, (G x).Nonempty := fun x ↦ by
    obtain ⟨a, ha, hax⟩ := hSl x
    exact ⟨_, ⟨⟨a, ha⟩, hax.le, rfl⟩⟩
  have hGbdd : ∀ x, BddAbove (G x) := fun x ↦ by
    obtain ⟨a, ha, hax⟩ := hSu x
    refine ⟨((F ⟨a, ha⟩ : T) : ℝ), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have : y ≤ ⟨a, ha⟩ := (show (y : ℝ) ≤ a from hy.trans hax.le)
    exact F.monotone this
  let h : ℝ → ℝ := fun x ↦ sSup (G x)
  have hmono : Monotone h := fun x x' hxx ↦
    csSup_le_csSup (hGbdd x') (hGne x) (image_mono fun y hy ↦ hy.trans hxx)
  have hext : ∀ a : S, h a = (F a : ℝ) := by
    intro a
    apply le_antisymm
    · refine csSup_le (hGne _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact F.monotone hy
    · exact le_csSup (hGbdd _) ⟨a, show (a : ℝ) ≤ (a : ℝ) from le_rfl, rfl⟩
  have hstrict : StrictMono h := by
    intro x x' hxx
    obtain ⟨a₁, ha₁, h1, h1'⟩ := hS.exists_between hxx
    obtain ⟨a₂, ha₂, h2, h2'⟩ := hS.exists_between h1'
    have : h x ≤ (F ⟨a₁, ha₁⟩ : ℝ) := by
      refine csSup_le (hGne _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact F.monotone (show (y : ℝ) ≤ a₁ from hy.trans h1.le)
    calc h x ≤ (F ⟨a₁, ha₁⟩ : ℝ) := this
      _ < (F ⟨a₂, ha₂⟩ : ℝ) := F.strictMono (show (a₁ : ℝ) < a₂ from h2)
      _ = h a₂ := (hext ⟨a₂, ha₂⟩).symm
      _ ≤ h x' := hmono h2'.le
  have hTsub : T ⊆ range h := fun t ht ↦ ⟨(F.symm ⟨t, ht⟩ : ℝ), by
    rw [hext]; simp⟩
  have hdense : DenseRange h := hT.mono hTsub
  have hcont : Continuous h := hmono.continuous_of_denseRange hdense
  have hTu : ∀ b : ℝ, ∃ a, b ≤ h a := fun b ↦ by
    obtain ⟨z, hz, hz'⟩ := hT.exists_between (show b < b + 1 by linarith)
    obtain ⟨y, hy⟩ := hTsub hz
    exact ⟨y, hy ▸ hz'.1.le⟩
  have hTl : ∀ b : ℝ, ∃ a, h a ≤ b := fun b ↦ by
    obtain ⟨z, hz, hz'⟩ := hT.exists_between (show b - 1 < b by linarith)
    obtain ⟨y, hy⟩ := hTsub hz
    exact ⟨y, hy ▸ hz'.2.le⟩
  have hsurj : Function.Surjective h :=
    hcont.surjective (tendsto_atTop_atTop_of_monotone hmono hTu)
      (tendsto_atBot_atBot_of_monotone hmono hTl)
  exact ⟨(StrictMono.orderIsoOfSurjective h hstrict hsurj).toHomeomorph, fun a ↦ hext a⟩

/-- Cantor's back-and-forth: an increasing homeomorphism of `ℝ` mapping a countable dense set
`S` onto a countable dense set `T` and `a ∈ S` to `b ∈ T`. -/
theorem exists_homeo_of_countable_dense {S T : Set ℝ} (hS : Dense S) (hSc : S.Countable)
    (hT : Dense T) (hTc : T.Countable) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ T) :
    ∃ h : ℝ ≃ₜ ℝ, h '' S = T ∧ h a = b := by
  obtain ⟨φS⟩ := nonempty_orderIso_rat hS hSc
  obtain ⟨φT⟩ := nonempty_orderIso_rat hT hTc
  let F : S ≃o T := φS.trans ((OrderIso.addRight (φT ⟨b, hb⟩ - φS ⟨a, ha⟩)).trans φT.symm)
  have hF : F ⟨a, ha⟩ = ⟨b, hb⟩ := by
    simp [F]
  obtain ⟨h, hh⟩ := exists_homeo_extend hS hT F
  refine ⟨h, ?_, ?_⟩
  · ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      have := hh ⟨s, hs⟩
      simp only at this
      rw [this]
      exact (F ⟨s, hs⟩).2
    · intro ht
      refine ⟨(F.symm ⟨t, ht⟩ : ℝ), (F.symm ⟨t, ht⟩).2, ?_⟩
      rw [hh]
      simp
  · have := hh ⟨a, ha⟩
    simp only at this
    rw [this, hF]

end Order

namespace PtReal

variable {D : Set ℝ}

lemma continuous_homeo (h : ℝ ≃ₜ ℝ) (hfin : (h '' D \ D).Finite) :
    Continuous (fun p : PtReal D ↦ (mk (h (r p)) : PtReal D)) := by
  rw [continuous_def]
  intro s hs
  rw [isOpen_iff']
  intro p hp
  obtain ⟨V, hV, hpV, hVs⟩ := exists_isOpen_of_mem_isOpen hs hp
  refine ⟨h ⁻¹' (V \ ((h '' D \ D) \ {h (r p)})), ?_, ⟨hpV, fun h' ↦ h'.2 rfl⟩, ?_⟩
  · exact (hV.sdiff hfin.sdiff.isClosed).preimage h.continuous
  · rintro y ⟨⟨hyV, hyF⟩, hyD⟩
    by_cases hz : h (r y) ∈ D
    · exact hVs ⟨hyV, hz⟩
    · have : h (r y) = h (r p) := by
        by_contra hne
        exact hyF ⟨⟨⟨_, hyD, rfl⟩, hz⟩, hne⟩
      have hyp : y = p := r_injective (h.injective this)
      rw [hyp]; exact hp

/-- A homeomorphism of `ℝ` almost preserving `D` induces a homeomorphism of `PtReal D`. -/
def homeoOfFinite (h : ℝ ≃ₜ ℝ) (h1 : (h '' D \ D).Finite) (h2 : (D \ h '' D).Finite) :
    PtReal D ≃ₜ PtReal D where
  toFun p := mk (h (r p))
  invFun p := mk (h.symm (r p))
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_homeo h h1
  continuous_invFun := by
    refine continuous_homeo h.symm ?_
    refine (h2.image h.symm).subset ?_
    rintro x ⟨⟨d, hd, rfl⟩, hxD⟩
    exact ⟨d, ⟨hd, fun ⟨x', hx', hx'd⟩ ↦ hxD (by rw [← hx'd]; simpa using hx')⟩, rfl⟩

lemma homogeneousSpace_of (hD : ∀ a b : ℝ, ∃ h : ℝ ≃ₜ ℝ, h a = b ∧
    (h '' D \ D).Finite ∧ (D \ h '' D).Finite) (p p' : PtReal D) :
    ∃ φ : PtReal D ≃ₜ PtReal D, φ p = p' := by
  obtain ⟨h, hab, h1, h2⟩ := hD (r p) (r p')
  refine ⟨homeoOfFinite h h1 h2, r_injective ?_⟩
  exact hab

end PtReal

/-- For reals `a` and `b` there is an increasing homeomorphism of `ℝ` mapping `a` to `b` and
almost preserving the set of rationals. -/
lemma exists_homeo_rat (a b : ℝ) : ∃ h : ℝ ≃ₜ ℝ, h a = b ∧
    (h '' range ((↑) : ℚ → ℝ)) ⊆ insert b (range ((↑) : ℚ → ℝ)) ∧
    range ((↑) : ℚ → ℝ) ⊆ insert b (h '' range ((↑) : ℚ → ℝ)) := by
  set Q : Set ℝ := range ((↑) : ℚ → ℝ) with hQ
  have hQd : Dense Q := Rat.denseRange_cast
  have hQc : Q.Countable := countable_range _
  have hSd : Dense (insert a Q) := hQd.mono (subset_insert _ _)
  have hTd : Dense (insert b Q) := hQd.mono (subset_insert _ _)
  obtain ⟨h, hST, hab⟩ := exists_homeo_of_countable_dense hSd (hQc.insert _) hTd (hQc.insert _)
    (mem_insert a Q) (mem_insert b Q)
  refine ⟨h, hab, ?_, ?_⟩
  · intro y hy
    rw [← hST]
    obtain ⟨x, hx, rfl⟩ := hy
    exact mem_image_of_mem h (mem_insert_of_mem _ hx)
  · intro y hy
    have : y ∈ h '' insert a Q := by rw [hST]; exact mem_insert_of_mem _ hy
    obtain ⟨x, hx | hx, rfl⟩ := this
    · left; rw [hx, hab]
    · exact .inr ⟨x, hx, rfl⟩

/-- Homeomorphisms of `ℝ` moving `a` to `b` and almost preserving the set of rationals. -/
lemma exists_homeo_rat_finite (a b : ℝ) : ∃ h : ℝ ≃ₜ ℝ, h a = b ∧
    (h '' range ((↑) : ℚ → ℝ) \ range ((↑) : ℚ → ℝ)).Finite ∧
    (range ((↑) : ℚ → ℝ) \ h '' range ((↑) : ℚ → ℝ)).Finite := by
  obtain ⟨h, hab, h1, h2⟩ := exists_homeo_rat a b
  refine ⟨h, hab, (finite_singleton b).subset ?_, (finite_singleton b).subset ?_⟩
  · intro y hy
    rcases h1 hy.1 with h | h
    · exact h
    · exact absurd h hy.2
  · intro y hy
    rcases h2 hy.1 with h | h
    · exact h
    · exact absurd h hy.2

/-- Homeomorphisms of `ℝ` moving `a` to `b` and almost preserving the set of irrationals. -/
lemma exists_homeo_irr_finite (a b : ℝ) : ∃ h : ℝ ≃ₜ ℝ, h a = b ∧
    (h '' (range ((↑) : ℚ → ℝ))ᶜ \ (range ((↑) : ℚ → ℝ))ᶜ).Finite ∧
    ((range ((↑) : ℚ → ℝ))ᶜ \ h '' (range ((↑) : ℚ → ℝ))ᶜ).Finite := by
  obtain ⟨h, hab, h1, h2⟩ := exists_homeo_rat a b
  refine ⟨h, hab, (finite_singleton b).subset ?_, (finite_singleton b).subset ?_⟩
  · rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    have hyQ : h x ∈ range ((↑) : ℚ → ℝ) := by
      by_contra hc
      exact hy hc
    rcases h2 hyQ with h' | ⟨x', hx', hxx⟩
    · exact h'
    · exact absurd (h.injective hxx ▸ hx') hx
  · intro y hy
    obtain ⟨x, rfl⟩ := h.surjective y
    have hxQ : x ∈ range ((↑) : ℚ → ℝ) := by
      by_contra hc
      exact hy.2 ⟨x, hc, rfl⟩
    rcases h1 ⟨x, hxQ, rfl⟩ with h' | h'
    · exact h'
    · exact absurd h' hy.1

end PiBase
