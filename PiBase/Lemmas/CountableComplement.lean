module

public import Mathlib
public import PiBase.Properties.StronglyChoquetSpace
public import PiBase.Properties.StrategicRothbergerSpace

/-!
# Spaces whose nonempty open sets have countable complements

Many properties of cocountable-like topologies (cocountable `ℝ`, its products with indiscrete
spaces, …) follow from the single fact that every nonempty open set has countable complement
(together with the space being uncountable).
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

variable {X : Type*} [TopologicalSpace X]

/-- If every nonempty open set has countable complement, then the space is hereditarily
Lindelöf. -/
theorem hereditarilyLindelofSpace_of_countable_compl
    (h : ∀ U : Set X, IsOpen U → U.Nonempty → Uᶜ.Countable) : HereditarilyLindelofSpace X := by
  classical
  refine ⟨fun s _ ↦ isLindelof_of_countable_subcover fun {ι} U hU hsU ↦ ?_⟩
  by_cases hne : ∃ i, (U i).Nonempty
  · obtain ⟨i₀, hi₀⟩ := hne
    have : Nonempty ι := ⟨i₀⟩
    have hex : ∀ y ∈ s, ∃ i, y ∈ U i := fun y hy ↦ mem_iUnion.1 (hsU hy)
    choose! j hj using hex
    refine ⟨insert i₀ (j '' (s ∩ (U i₀)ᶜ)),
      (((h _ (hU i₀) hi₀).mono inter_subset_right).image j).insert i₀, fun y hy ↦ ?_⟩
    by_cases hy₀ : y ∈ U i₀
    · exact mem_biUnion (mem_insert _ _) hy₀
    · exact mem_biUnion (mem_insert_of_mem _ (mem_image_of_mem j ⟨hy, hy₀⟩)) (hj y hy)
  · push Not at hne
    refine ⟨∅, countable_empty, fun y hy ↦ ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hsU hy)
    exact absurd hi (hne i ▸ notMem_empty y)

/-- If every nonempty open set has countable complement and the space is uncountable, then
any two nonempty open sets intersect. -/
theorem preirreducibleSpace_of_countable_compl
    (h : ∀ U : Set X, IsOpen U → U.Nonempty → Uᶜ.Countable)
    (hX : ¬(univ : Set X).Countable) : PreirreducibleSpace X := by
  refine ⟨fun u v hu hv hu' hv' ↦ ?_⟩
  rw [univ_inter] at hu' hv' ⊢
  by_contra hne
  rw [not_nonempty_iff_eq_empty, ← compl_univ_iff, compl_inter] at hne
  exact hX (hne ▸ (h u hu hu').union (h v hv hv'))

/-- If every nonempty open set has countable complement and the space is uncountable, then
every countable family of nonempty open sets has nonempty intersection. -/
theorem nonempty_iInter_of_countable_compl
    (h : ∀ U : Set X, IsOpen U → U.Nonempty → Uᶜ.Countable)
    (hX : ¬(univ : Set X).Countable) {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n))
    (hne : ∀ n, (U n).Nonempty) : (⋂ n, U n).Nonempty := by
  by_contra hne'
  rw [not_nonempty_iff_eq_empty, ← compl_univ_iff, compl_iInter] at hne'
  exact hX (hne' ▸ countable_iUnion fun n ↦ h _ (hU n) (hne n))

/-- If every nonempty open set has countable complement and the space is uncountable, then
the space is strongly Choquet (the second player can just copy the first player's move). -/
theorem stronglyChoquetSpace_of_countable_compl
    (h : ∀ U : Set X, IsOpen U → U.Nonempty → Uᶜ.Countable)
    (hX : ¬(univ : Set X).Countable) : StronglyChoquetSpace X :=
  ⟨⟨fun n h ↦ (h (Fin.last n)).2, fun _ _ ho hm ↦ ⟨ho, hm, subset_rfl⟩,
    fun _ hm _ ↦ nonempty_iInter_of_countable_compl h hX (fun n ↦ (hm n).1)
      fun n ↦ ⟨_, (hm n).2⟩⟩⟩

/-- If every nonempty open set has countable complement and the space is uncountable, then
the space is not a countable disjoint union of two or more nonempty closed sets. -/
theorem subsingleton_of_countable_compl
    (h : ∀ U : Set X, IsOpen U → U.Nonempty → Uᶜ.Countable)
    (hX : ¬(univ : Set X).Countable) (F : ℕ → Set X) (hF : ∀ n, IsClosed (F n))
    (hd : Pairwise fun i j ↦ Disjoint (F i) (F j)) (hU : ⋃ n, F n = univ) :
    {n | (F n).Nonempty}.Subsingleton := by
  intro i hi j hj
  by_contra hij
  have hc : ∀ n, (F n).Countable := fun n ↦ by
    by_cases hn : (F n)ᶜ.Nonempty
    · simpa using h _ (hF n).isOpen_compl hn
    · exfalso
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hn
      by_cases hni : n = i
      · subst hni
        obtain ⟨y, hy⟩ := hj
        exact (hd hij).ne_of_mem (hn ▸ mem_univ y) hy rfl
      · obtain ⟨y, hy⟩ := hi
        exact (hd hni).ne_of_mem (hn ▸ mem_univ y) hy rfl
  exact hX (hU ▸ countable_iUnion hc)

/-- If every nonempty open set has countable complement, then the second player has a winning
strategy in the Rothberger game: first cover a fixed point, then enumerate the countably many
points outside the chosen open set and cover them one by one. -/
theorem strategicRothbergerSpace_of_countable_compl [Nonempty X]
    (hc : ∀ U : Set X, IsOpen U → U.Nonempty → Uᶜ.Countable) : StrategicRothbergerSpace X := by
  classical
  let x₀ : X := Classical.arbitrary X
  let U₀ : Set (Set X) → Set X := fun 𝒰 ↦
    if h : ∃ V ∈ 𝒰, x₀ ∈ V then h.choose else ∅
  let enum : Set X → ℕ → X := fun F ↦
    if h : F.Countable ∧ F.Nonempty then (h.1.exists_eq_range h.2).choose else fun _ ↦ x₀
  let cover : Set (Set X) → X → Set (Set X) := fun 𝒰 z ↦
    if h : ∃ V ∈ 𝒰, z ∈ V then {h.choose} else ∅
  have hcover : ∀ 𝒰 z, cover 𝒰 z ⊆ 𝒰 ∧ (cover 𝒰 z).Subsingleton := fun 𝒰 z ↦ by
    simp only [cover]
    split_ifs with h
    · exact ⟨singleton_subset_iff.2 h.choose_spec.1, subsingleton_singleton⟩
    · exact ⟨empty_subset _, subsingleton_empty⟩
  have hex : ∀ 𝒰 : Set (Set X), IsOpenSetCover 𝒰 → ∀ z, ∃ V ∈ 𝒰, z ∈ V :=
    fun 𝒰 h𝒰 z ↦ by simpa using (h𝒰.2.symm ▸ mem_univ z : z ∈ ⋃₀ 𝒰)
  have hcover' : ∀ 𝒰 : Set (Set X), IsOpenSetCover 𝒰 → ∀ z, z ∈ ⋃₀ cover 𝒰 z :=
    fun 𝒰 h𝒰 z ↦ by
      simp only [cover, dite_eq_left (hex 𝒰 h𝒰 z)]
      simpa using (hex 𝒰 h𝒰 z).choose_spec.2
  let pt : (n : ℕ) → (Fin (n + 1) → Set (Set X)) → X := fun n h ↦
    if n = 0 then x₀ else enum (U₀ (h 0))ᶜ (n - 1)
  refine ⟨fun n h ↦ cover (h (Fin.last n)) (pt n h), fun n h ↦ hcover _ _, fun 𝒰 h𝒰 ↦ ?_⟩
  have key : ∀ n, cover (𝒰 n) (pt n fun i ↦ 𝒰 i) =
      cover (𝒰 n) (if n = 0 then x₀ else enum (U₀ (𝒰 0))ᶜ (n - 1)) := fun n ↦ by
    simp [pt]
  simp only [Fin.val_last, key]
  refine ⟨fun U hU ↦ ?_, eq_univ_of_forall fun z ↦ ?_⟩
  · obtain ⟨S, ⟨n, rfl⟩, hUS⟩ := hU
    exact (h𝒰 n).1 U ((hcover _ _).1 hUS)
  · have h0 := hex _ (h𝒰 0) x₀
    have hU₀ : U₀ (𝒰 0) = h0.choose := dite_eq_left h0
    by_cases hz : z ∈ U₀ (𝒰 0)
    · refine mem_sUnion.2 ⟨h0.choose, mem_iUnion.2 ⟨0, ?_⟩, hU₀ ▸ hz⟩
      simp [cover, dite_eq_left h0]
    · have hopen : IsOpen (U₀ (𝒰 0)) := hU₀ ▸ (h𝒰 0).1 _ h0.choose_spec.1
      have hcnt : (U₀ (𝒰 0))ᶜ.Countable :=
        hc _ hopen (nonempty_of_mem (hU₀ ▸ h0.choose_spec.2 : x₀ ∈ U₀ (𝒰 0)))
      have hc' : (U₀ (𝒰 0))ᶜ.Countable ∧ (U₀ (𝒰 0))ᶜ.Nonempty := ⟨hcnt, z, hz⟩
      have he : (U₀ (𝒰 0))ᶜ = range (enum (U₀ (𝒰 0))ᶜ) := by
        simp only [enum, dite_eq_left hc']
        exact (hc'.1.exists_eq_range hc'.2).choose_spec
      obtain ⟨k, hk⟩ : z ∈ range (enum (U₀ (𝒰 0))ᶜ) := he ▸ hz
      have := hcover' _ (h𝒰 (k + 1)) z
      obtain ⟨V, hV, hzV⟩ := mem_sUnion.1 this
      refine mem_sUnion.2 ⟨V, mem_iUnion.2 ⟨k + 1, ?_⟩, hzV⟩
      simpa [← hk] using hV

end PiBase
