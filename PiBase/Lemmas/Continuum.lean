module

public import Mathlib

/-!
# Lemmas about continua (compact connected Hausdorff spaces)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- In a compact Hausdorff space, if the connected component of `x` is contained in an open set
`U`, then there is a clopen set `W` with `x ∈ W ⊆ U`. -/
theorem exists_isClopen_of_connectedComponent_subset {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] {x : X} {U : Set X} (hU : IsOpen U)
    (hxU : connectedComponent x ⊆ U) : ∃ W, IsClopen W ∧ x ∈ W ∧ W ⊆ U := by
  rw [connectedComponent_eq_iInter_isClopen] at hxU
  have h : Disjoint Uᶜ (⋂ s : { s : Set X // IsClopen s ∧ x ∈ s }, (s : Set X)) :=
    disjoint_compl_left_iff_subset.2 hxU
  obtain ⟨u, hu⟩ := hU.isClosed_compl.isCompact.elim_finite_subfamily_closed _
    (fun s : { s : Set X // IsClopen s ∧ x ∈ s } ↦ s.2.1.1) h
  refine ⟨⋂ s ∈ u, (s : Set X), isClopen_biInter_finset fun s _ ↦ s.2.1,
    mem_iInter₂.2 fun s _ ↦ s.2.2, ?_⟩
  exact disjoint_compl_left_iff_subset.1 hu

/-- Boundary bumping, in the form needed for Sierpiński's theorem. Let `K` be a closed
preconnected set in a compact Hausdorff space, and let `A`, `B` be disjoint closed sets, both
meeting `K`. Then there is a closed preconnected `K' ⊆ K` disjoint from `B` that meets `A` and
is not contained in `A`. -/
theorem exists_subcontinuum_of_disjoint {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {K A B : Set X} (hK : IsClosed K) (hKc : IsPreconnected K)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) {a : X} (haK : a ∈ K)
    (haA : a ∈ A) (hKB : (K ∩ B).Nonempty) :
    ∃ K' ⊆ K, IsClosed K' ∧ IsPreconnected K' ∧ Disjoint K' B ∧ (K' ∩ A).Nonempty ∧
      ¬K' ⊆ A := by
  obtain ⟨V, hVo, hAV, hVB⟩ := normal_exists_closure_subset hA hB.isOpen_compl
    (subset_compl_iff_disjoint_right.2 hAB)
  set L := K ∩ closure V
  have hL : IsClosed L := hK.inter isClosed_closure
  have haL : a ∈ L := ⟨haK, subset_closure (hAV haA)⟩
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
  set x₀ : L := ⟨a, haL⟩
  have hLB : Disjoint L B := Set.disjoint_left.2 fun z hz hzB ↦ hVB hz.2 hzB
  refine ⟨(↑) '' connectedComponent x₀, (image_subset_range _ _).trans
      (Subtype.range_coe.subset.trans inter_subset_left),
    hL.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent,
    isPreconnected_connectedComponent.image _ continuous_subtypeVal.continuousOn,
    hLB.mono_left ((image_subset_range _ _).trans Subtype.range_coe.subset),
    ⟨a, ⟨x₀, mem_connectedComponent, rfl⟩, haA⟩, fun hsub ↦ ?_⟩
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isClopen_of_connectedComponent_subset
    (hVo.preimage continuous_subtypeVal) (fun z hz ↦ hAV (hsub ⟨z, hz, rfl⟩))
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.1 hW.2
  set W' : Set X := (↑) '' W
  have hW'c : IsClosed W' := hL.isClosedEmbedding_subtypeVal.isClosedMap _ hW.1
  have hW'eq : K ∩ (O ∩ V) = W' := by
    ext z
    constructor
    · rintro ⟨hzK, hzO, hzV⟩
      refine ⟨⟨z, hzK, subset_closure hzV⟩, ?_, rfl⟩
      rw [← hOW]
      exact hzO
    · rintro ⟨z, hzW, rfl⟩
      refine ⟨z.2.1, ?_, hWV hzW⟩
      rw [← hOW] at hzW
      exact hzW
  obtain ⟨b, hbK, hbB⟩ := hKB
  have hbW : b ∉ W' := fun ⟨z, _, hz⟩ ↦ hLB.ne_of_mem z.2 hbB hz
  obtain ⟨z, hzK, hz1, hz2⟩ := hKc _ _ (hO.inter hVo) hW'c.isOpen_compl
    (fun z hz ↦ (em (z ∈ W')).elim (fun h ↦ .inl (hW'eq ▸ h |>.2))
      fun h ↦ .inr h)
    ⟨a, hW'eq ▸ ⟨x₀, hxW, rfl⟩⟩ ⟨b, hbK, hbW⟩
  exact hz2 (hW'eq ▸ ⟨hzK, hz1⟩)

/-- *Sierpiński's theorem*: a compact connected Hausdorff space is not a countable union of at
least two nonempty pairwise disjoint closed sets. -/
theorem subsingleton_of_compactSpace_of_preconnectedSpace {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [PreconnectedSpace X] (F : ℕ → Set X)
    (hF : ∀ n, IsClosed (F n)) (hd : Pairwise fun i j ↦ Disjoint (F i) (F j))
    (hU : ⋃ n, F n = univ) : {n | (F n).Nonempty}.Subsingleton := by
  intro i hi j hj
  by_contra hij
  let Good : Set X → Prop := fun K ↦ IsClosed K ∧ IsPreconnected K ∧
    ∃ i j, i ≠ j ∧ (K ∩ F i).Nonempty ∧ (K ∩ F j).Nonempty
  have hcov : ∀ z : X, ∃ k, z ∈ F k := fun z ↦ mem_iUnion.1 (hU.symm ▸ mem_univ z)
  have step : ∀ (K : {K // Good K}) (n : ℕ), ∃ K' : {K // Good K},
      K'.1 ⊆ K.1 ∧ Disjoint K'.1 (F n) := by
    rintro ⟨K, hKc, hKp, i, j, hij, hi, hj⟩ n
    by_cases hKn : Disjoint K (F n)
    · exact ⟨⟨K, hKc, hKp, i, j, hij, hi, hj⟩, subset_rfl, hKn⟩
    obtain ⟨m, hmn, ⟨a, haK, haA⟩⟩ : ∃ m, m ≠ n ∧ (K ∩ F m).Nonempty := by
      by_cases hin : i = n
      · exact ⟨j, fun h ↦ hij (hin.trans h.symm), hj⟩
      · exact ⟨i, hin, hi⟩
    obtain ⟨K', hK'K, hK'c, hK'p, hK'B, hK'A, hK'nA⟩ := exists_subcontinuum_of_disjoint hKc hKp
      (hF m) (hF n) (hd hmn) haK haA (not_disjoint_iff_nonempty_inter.1 hKn)
    obtain ⟨z, hzK', hzA⟩ := not_subset.1 hK'nA
    obtain ⟨k, hk⟩ := hcov z
    exact ⟨⟨K', hK'c, hK'p, m, k, fun h ↦ hzA (h ▸ hk), hK'A, z, hzK', hk⟩, hK'K, hK'B⟩
  choose g hg using step
  let K₀ : {K // Good K} := ⟨univ, isClosed_univ, isPreconnected_univ, i, j, hij,
    by simpa using hi, by simpa using hj⟩
  let s : ℕ → {K // Good K} := fun n ↦ Nat.rec K₀ (fun n K ↦ g K n) n
  have hs : ∀ n, s (n + 1) = g (s n) n := fun n ↦ rfl
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ (s n).1) (fun n ↦ by rw [hs]; exact (hg _ _).1)
    (fun n ↦ by obtain ⟨_, _, _, _, _, _, ⟨w, hw, -⟩, -⟩ := s n; exact ⟨w, hw⟩)
    (s 0).2.1.isCompact (fun n ↦ (s n).2.1)
  obtain ⟨k, hk⟩ := hcov z
  have hz' : z ∈ (s (k + 1)).1 := mem_iInter.1 hz (k + 1)
  rw [hs] at hz'
  exact Set.disjoint_left.1 (hg _ _).2 hz' hk


end PiBase
