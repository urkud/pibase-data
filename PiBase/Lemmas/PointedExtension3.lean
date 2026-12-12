module

public import Mathlib
public import PiBase.Lemmas.PointedExtension
public import PiBase.Lemmas.Network
public import PiBase.Properties.MeagerSpace
public import PiBase.Properties.SigmaConnectedSpace
public import PiBase.Properties.LocallyCountableSpace
public import PiBase.Properties.LocallyMetrizableSpace
public import PiBase.Properties.HasSigmaLocallyFiniteKNetwork
public import PiBase.Properties.HasClosedDiscreteSubsetOfSizeContinuum

/-!
# Generic traits of the pointed extensions of `ℝ`, part 3
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

namespace PtReal

variable {D : Set ℝ}

lemma isClosed_singleton' (p : PtReal D) : IsClosed ({p} : Set (PtReal D)) := by
  have := (isClosed_singleton (x := r p)).preimage (continuous_r (D := D))
  convert this using 1
  ext y
  simp [r_injective.eq_iff]

lemma isClosed_preimage_r_compl : IsClosed (r ⁻¹' Dᶜ : Set (PtReal D)) :=
  isOpen_preimage_r_D.isClosed_compl

lemma meagerSpace (hD : Dense D) (hc : D.Countable) : MeagerSpace (PtReal D) := by
  refine ⟨?_⟩
  have := hc.to_subtype
  rw [isMeagre_iff_countable_union_isNowhereDense]
  refine ⟨insert (r ⁻¹' Dᶜ) (range fun q : D ↦ ({mk (q : ℝ)} : Set (PtReal D))), ?_,
    (countable_range _).insert _, fun x _ ↦ ?_⟩
  · rintro t (rfl | ⟨q, rfl⟩)
    · rw [isClosed_preimage_r_compl.isNowhereDense_iff, ← Set.not_nonempty_iff_eq_empty]
      rintro ⟨y, hy⟩
      have hyD : y ∈ r ⁻¹' Dᶜ := interior_subset hy
      obtain ⟨V, hV, hyV, hVs⟩ := exists_isOpen_of_mem_isOpen isOpen_interior hy
      obtain ⟨d, hd, hdD⟩ := hD.inter_open_nonempty V hV ⟨_, hyV⟩
      exact (interior_subset (hVs (show mk d ∈ r ⁻¹' (V ∩ D) from ⟨hd, hdD⟩))) hdD
    · rw [(isClosed_singleton' _).isNowhereDense_iff, ← Set.not_nonempty_iff_eq_empty]
      rintro ⟨y, hy⟩
      obtain ⟨z, hz, hzy⟩ := exists_mem_ne hD isOpen_interior hy
      exact hzy ((interior_subset hz).trans (interior_subset hy).symm)
  · by_cases hx : r x ∈ D
    · exact ⟨_, Or.inr ⟨⟨r x, hx⟩, rfl⟩, show x = mk (r x) from rfl⟩
    · exact ⟨_, Or.inl rfl, hx⟩

lemma locallyCountableSpace (hc : D.Countable) : LocallyCountableSpace (PtReal D) := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun U hU ↦ hU.1) ?_⟩
  intro p s hps hs
  obtain ⟨V, hV, hpV, hVs⟩ := exists_isOpen_of_mem_isOpen hs hps
  refine ⟨{q | r q = r p ∨ (r q ∈ V ∧ r q ∈ D)}, ⟨isOpen_basic _ hV hpV, ?_⟩, .inl rfl, ?_⟩
  · refine (((countable_singleton (r p)).union hc).preimage_of_injOn
      r_injective.injOn).mono ?_
    rintro q (h | h)
    · exact .inl h
    · exact .inr h.2
  · rintro y (h | h)
    · rw [r_injective h]; exact hps
    · exact hVs h

lemma hasClosedDiscreteSubsetOfSizeContinuum (h : Cardinal.mk (Dᶜ : Set ℝ) = Cardinal.continuum) :
    HasClosedDiscreteSubsetOfSizeContinuum (PtReal D) := by
  refine ⟨⟨r ⁻¹' Dᶜ, isClosed_preimage_r_compl, ?_, ?_⟩⟩
  · rw [discreteTopology_iff_isOpen_singleton]
    intro a
    have : IsOpen {p : PtReal D | r p = r a.1 ∨ (r p ∈ univ ∧ r p ∈ D)} :=
      isOpen_basic _ isOpen_univ trivial
    convert this.preimage (continuous_subtypeVal (p := (· ∈ r ⁻¹' Dᶜ))) using 1
    ext b
    simp only [mem_singleton_iff, mem_preimage, mem_univ, true_and]
    constructor
    · rintro rfl; exact .inl rfl
    · rintro (hb | hb)
      · exact Subtype.ext (r_injective hb)
      · exact absurd hb b.2
  · rw [← h, ← Cardinal.mk_image_eq (r_injective (D := D)), image_preimage_eq _ r_surjective]

/-- The open neighborhood `{p} ∪ D` of `p` carries the topology induced from `ℝ`. -/
lemma isInducing_nbhd (p : PtReal D) : Topology.IsInducing
    (fun u : {q : PtReal D | r q = r p ∨ (r q ∈ univ ∧ r q ∈ D)} ↦ r u.1) := by
  rw [Topology.isInducing_iff_nhds]
  intro a
  refine le_antisymm ((continuous_r.comp continuous_subtypeVal).tendsto a).le_comap ?_
  intro s hs
  obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ _ _).1 hs
  obtain ⟨hau, V, hV, haV, hVu⟩ := mem_nhds_iff'.1 hu
  rw [mem_comap]
  by_cases hap : r a.1 = r p
  · refine ⟨V, hV.mem_nhds haV, fun y hy ↦ hus ?_⟩
    rcases y.2 with h | h
    · have : y.1 = a.1 := r_injective (h.trans hap.symm)
      rw [mem_preimage, this]; exact hau
    · exact hVu ⟨hy, h.2⟩
  · have haD : r a.1 ∈ D := by
      rcases a.2 with h | h
      · exact absurd h hap
      · exact h.2
    refine ⟨V ∩ {r p}ᶜ, (hV.inter isOpen_compl_singleton).mem_nhds ⟨haV, hap⟩,
      fun y hy ↦ hus ?_⟩
    rcases y.2 with h | h
    · exact absurd h hy.2
    · exact hVu ⟨hy.1, h.2⟩

lemma locallyMetrizableSpace : LocallyMetrizableSpace (PtReal D) := by
  refine ⟨fun p ↦ ⟨{q | r q = r p ∨ (r q ∈ univ ∧ r q ∈ D)},
    (isOpen_basic _ isOpen_univ trivial).mem_nhds (.inl rfl), ?_⟩⟩
  have hind := isInducing_nbhd p
  exact (Topology.IsEmbedding.mk hind (fun a b h ↦ Subtype.ext (r_injective h))).metrizableSpace

lemma not_sigmaConnectedSpace (f : ℕ → ℝ) (hfi : Function.Injective f) (hf : range f = D)
    (hDc : Dᶜ.Nonempty) : ¬SigmaConnectedSpace (PtReal D) := by
  rintro ⟨h⟩
  let F : ℕ → Set (PtReal D) := fun n ↦ Nat.casesOn n (r ⁻¹' Dᶜ) fun m ↦ {mk (f m)}
  have hF0 : ∀ x, x ∈ F 0 ↔ r x ∉ D := fun _ ↦ Iff.rfl
  have hFs : ∀ m x, x ∈ F (m + 1) ↔ x = mk (f m) := fun _ _ ↦ Iff.rfl
  have hfD : ∀ m, f m ∈ D := fun m ↦ hf ▸ mem_range_self m
  have hcl : ∀ n, IsClosed (F n) := by
    rintro (_ | m)
    · exact isClosed_preimage_r_compl
    · exact isClosed_singleton' _
  have hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    cases i with
    | zero =>
      cases j with
      | zero => exact hij rfl
      | succ j =>
        rw [hF0] at hxi
        rw [hFs] at hxj
        exact hxi (by rw [hxj]; exact hfD j)
    | succ i =>
      cases j with
      | zero =>
        rw [hF0] at hxj
        rw [hFs] at hxi
        exact hxj (by rw [hxi]; exact hfD i)
      | succ j =>
        rw [hFs] at hxi hxj
        have := hfi (mk_injective (hxi.symm.trans hxj))
        exact hij (by rw [this])
  have hcov : ⋃ n, F n = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : r x ∈ D
    · have hx : r x ∈ range f := by rw [hf]; exact hx
      obtain ⟨m, hm⟩ := hx
      exact mem_iUnion.2 ⟨m + 1, (hFs _ _).2 (r_injective hm.symm)⟩
    · exact mem_iUnion.2 ⟨0, hx⟩
  have hsub := h F hcl hdisj hcov
  obtain ⟨z, hz⟩ := hDc
  exact absurd (hsub (show 0 ∈ {n | (F n).Nonempty} from ⟨mk z, hz⟩)
    (show 1 ∈ {n | (F n).Nonempty} from ⟨mk (f 0), (hFs 0 _).2 rfl⟩)) (by norm_num)

end PtReal

end PiBase
