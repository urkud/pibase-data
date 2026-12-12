module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HasGenericPoint
public import PiBase.Properties.CountablyInfinite
public import PiBase.Properties.HasIsolatedPoint
public import PiBase.Properties.CountablyManySelfMaps
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Spaces.GenericPointCofinite

/-!
# Traits of `GenericPointCofinite` (S000048)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.GenericPointCofinite

/-- The generic point `p` of `GenericPointCofinite`. -/
def p : GenericPointCofinite := WithTopology.toTopology _ none

instance : Countable GenericPointCofinite := Countable.of_equiv _ (WithTopology.equiv _ _).symm

theorem isOpen_gen_iff {t : Set (Option ℕ)} :
    IsOpen[generateFrom {S | none ∈ S ∧ Sᶜ.Finite}] t ↔ t = ∅ ∨ (none ∈ t ∧ tᶜ.Finite) := by
  constructor
  · intro h
    induction h with
    | basic s hs => exact .inr hs
    | univ => exact .inr ⟨trivial, by simp⟩
    | inter s t _ _ ihs iht =>
      rcases ihs with rfl | ⟨hs1, hs2⟩
      · simp
      rcases iht with rfl | ⟨ht1, ht2⟩
      · simp
      exact .inr ⟨⟨hs1, ht1⟩, by rw [compl_inter]; exact hs2.union ht2⟩
    | sUnion S _ ih =>
      by_cases h : ∀ s ∈ S, s = ∅
      · exact .inl (sUnion_eq_empty.2 h)
      push Not at h
      obtain ⟨s, hsS, hs⟩ := h
      obtain ⟨hs1, hs2⟩ := (ih s hsS).resolve_left hs.ne_empty
      exact .inr ⟨⟨s, hsS, hs1⟩, hs2.subset (compl_subset_compl.2 (subset_sUnion_of_mem hsS))⟩
  · rintro (rfl | h)
    · exact @isOpen_empty _ (generateFrom _)
    · exact .basic _ h

/-- Open sets of `GenericPointCofinite`: `∅` and the cofinite sets containing `p`. -/
theorem isOpen_iff {s : Set GenericPointCofinite} : IsOpen s ↔ s = ∅ ∨ (p ∈ s ∧ sᶜ.Finite) := by
  have hs := WithTopology.toTopology_surjective
    (generateFrom {S : Set (Option ℕ) | none ∈ S ∧ Sᶜ.Finite})
  rw [WithTopology.isOpen_iff, isOpen_gen_iff, ← preimage_compl, ← preimage_empty,
    hs.preimage_injective.eq_iff]
  refine or_congr_right (and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · rw [← image_preimage_eq sᶜ hs]; exact h.image _
  · exact h.preimage (WithTopology.toTopology_injective _).injOn

theorem mem_of_isOpen {s : Set GenericPointCofinite} (hs : IsOpen s) (hne : s.Nonempty) :
    p ∈ s :=
  ((isOpen_iff.1 hs).resolve_left hne.ne_empty).1

theorem isOpen_compl_singleton {x : GenericPointCofinite} (hx : x ≠ p) : IsOpen ({x}ᶜ) :=
  isOpen_iff.2 (.inr ⟨hx.symm, by simp⟩)

theorem isClosed_iff {s : Set GenericPointCofinite} :
    IsClosed s ↔ s = univ ∨ (p ∉ s ∧ s.Finite) := by
  rw [← isOpen_compl_iff, isOpen_iff, compl_empty_iff, compl_compl, mem_compl_iff]

theorem p_specializes (x : GenericPointCofinite) : p ⤳ x :=
  specializes_iff_forall_open.2 fun _ hs hx ↦ mem_of_isOpen hs ⟨x, hx⟩

theorem some_ne_p (n : ℕ) : WithTopology.toTopology _ (some n) ≠ p := by
  simp [p]

/-- Every subset containing `p` is preconnected. -/
theorem isPreconnected_of_mem {s : Set GenericPointCofinite} (hs : p ∈ s) : IsPreconnected s :=
  fun _ _ hu hv _ ⟨x, _, hxu⟩ ⟨y, _, hyv⟩ ↦
    ⟨p, hs, mem_of_isOpen hu ⟨x, hxu⟩, mem_of_isOpen hv ⟨y, hyv⟩⟩

/-- Every infinite subset is preconnected. -/
theorem isPreconnected_of_infinite {s : Set GenericPointCofinite} (hs : s.Infinite) :
    IsPreconnected s := by
  intro u v hu hv _ ⟨x, _, hxu⟩ ⟨y, _, hyv⟩
  obtain ⟨-, hu⟩ := (isOpen_iff.1 hu).resolve_left (ne_of_mem_of_not_mem' hxu (by simp))
  obtain ⟨-, hv⟩ := (isOpen_iff.1 hv).resolve_left (ne_of_mem_of_not_mem' hyv (by simp))
  obtain ⟨z, hzs, hz⟩ := (hs.sdiff (hu.union hv)).nonempty
  simp only [mem_union, mem_compl_iff, not_or, not_not] at hz
  exact ⟨z, hzs, hz⟩

/-- S000048 has P000001. -/
@[pibase_trait]
theorem t0Space : T0Space GenericPointCofinite := by
  rw [t0Space_iff_inseparable]
  intro x y h
  by_contra hxy
  rw [inseparable_iff_forall_isOpen] at h
  by_cases hx : x = p
  · have hy : y ≠ p := fun hy ↦ hxy (hx.trans hy.symm)
    exact (h _ (isOpen_compl_singleton hy)).1 hxy rfl
  · exact (h _ (isOpen_compl_singleton hx)).2 (Ne.symm hxy) rfl

/-- S000048 has P000013 false. -/
@[pibase_trait]
theorem not_normalSpace : ¬NormalSpace GenericPointCofinite := by
  intro _
  have hc (n : ℕ) : IsClosed {WithTopology.toTopology _ (some n)} :=
    isClosed_iff.2 (.inr ⟨by simpa using (some_ne_p n).symm, finite_singleton _⟩)
  obtain ⟨U, V, hU, hV, hsU, htV, hUV⟩ := normal_separation (hc 0) (hc 1)
    (by simp)
  exact hUV.notMem_of_mem_left (mem_of_isOpen hU ⟨_, hsU rfl⟩) (mem_of_isOpen hV ⟨_, htV rfl⟩)

/-- S000048 has P000027. -/
@[pibase_trait]
theorem secondCountableTopology : SecondCountableTopology GenericPointCofinite := by
  refine isTopologicalBasis_opens.secondCountableTopology ?_
  refine (((countable_ofPred_finite_subset countable_univ).image compl).insert ∅).mono ?_
  intro s hs
  rcases isOpen_iff.1 hs with rfl | ⟨-, hs⟩
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨sᶜ, ⟨hs, subset_univ _⟩, compl_compl s⟩

/-- S000048 has P000042. -/
@[pibase_trait]
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace GenericPointCofinite := by
  rw [locallyPathConnectedSpace_iff_isOpen_pathComponentIn]
  intro x u hu
  by_cases hx : x ∈ u
  · have hp : p ∈ u := mem_of_isOpen hu ⟨x, hx⟩
    convert hu using 1
    refine Subset.antisymm pathComponentIn_subset fun y hy ↦ ?_
    exact ((p_specializes x).joinedIn hp hx).symm.trans ((p_specializes y).joinedIn hp hy)
  · convert isOpen_empty
    exact eq_empty_of_forall_notMem fun y hy ↦ hx (JoinedIn.mem hy).1

/-- S000048 has P000044 false. -/
@[pibase_trait]
theorem not_biconnectedSpace : ¬BiconnectedSpace GenericPointCofinite := by
  intro h
  set a : GenericPointCofinite := WithTopology.toTopology _ (some 0)
  have hA : ({p, a} : Set GenericPointCofinite).Finite := by simp
  refine h.not_partition {p, a} {p, a}ᶜ disjoint_compl_right (union_compl_self _)
    (isPreconnected_of_mem (mem_insert _ _))
    (isPreconnected_of_infinite hA.infinite_compl) ?_ hA.infinite_compl.nontrivial
  exact ⟨p, mem_insert _ _, a, by simp, (some_ne_p 0).symm⟩

/-- S000048 has P000138 false. -/
@[pibase_trait]
theorem not_countablyManySelfMaps : ¬CountablyManySelfMaps GenericPointCofinite := by
  classical
  rintro ⟨h⟩
  let g (S : Set ℕ) (x : GenericPointCofinite) : GenericPointCofinite :=
    match x.ofTopology with
    | none => p
    | some n => if n ∈ S then p else x
  have hgp (S : Set ℕ) (x : GenericPointCofinite) : g S x = p ∨ g S x = x := by
    simp only [g]
    split
    · exact .inl rfl
    · split_ifs <;> simp
  have hg (S : Set ℕ) : Continuous (g S) := by
    refine continuous_def.2 fun U hU ↦ ?_
    rcases isOpen_iff.1 hU with rfl | ⟨hp, hU⟩
    · simp
    refine isOpen_iff.2 (.inr ⟨by simpa [g, p] using hp, hU.subset fun x hx ↦ ?_⟩)
    rcases hgp S x with h | h
    · exact absurd (by rw [mem_preimage, h]; exact hp) hx
    · simpa [h] using hx
  let F (S : Set ℕ) : C(GenericPointCofinite, GenericPointCofinite) := ⟨g S, hg S⟩
  have hF : Function.Injective F := by
    intro S T hST
    ext n
    have := congrArg (fun f : C(GenericPointCofinite, GenericPointCofinite) ↦
      f (WithTopology.toTopology _ (some n)) = p) hST
    simp only [F, g, ContinuousMap.coe_mk] at this
    split_ifs at this <;> simp_all [some_ne_p]
  obtain ⟨i, hi⟩ := h.exists_injective_nat
  exact Function.cantor_injective _ (hi.comp hF)

/-- S000048 has P000139 false. -/
@[pibase_trait]
theorem not_hasIsolatedPoint : ¬HasIsolatedPoint GenericPointCofinite := by
  rintro ⟨x, hx⟩
  rcases isOpen_iff.1 hx with h | ⟨-, h⟩
  · exact (singleton_nonempty x).ne_empty h
  · exact infinite_univ ((finite_singleton x).union h |>.subset (by simp))

/-- S000048 has P000181. -/
@[pibase_trait]
theorem countablyInfinite : CountablyInfinite GenericPointCofinite where

/-- S000048 has P000201. -/
@[pibase_trait]
theorem hasGenericPoint : HasGenericPoint GenericPointCofinite :=
  ⟨p, isGenericPoint_iff_specializes.2 fun y ↦ by simp [p_specializes y]⟩

/-- S000048 has P000192. -/
@[pibase_trait]
theorem quasiSober : QuasiSober GenericPointCofinite := by
  refine ⟨fun {S} hS hSc ↦ ?_⟩
  rcases isClosed_iff.1 hSc with rfl | ⟨hp, hfin⟩
  · exact hasGenericPoint.exists_genericPoint
  obtain ⟨x, hx⟩ := hS.nonempty
  refine ⟨x, ?_⟩
  have hxc : IsClosed ({x} : Set GenericPointCofinite) :=
    isClosed_iff.2 (.inr ⟨fun h ↦ hp (h ▸ hx), finite_singleton x⟩)
  have hSx : IsClosed (S \ {x}) :=
    isClosed_iff.2 (.inr ⟨fun h ↦ hp h.1, hfin.sdiff⟩)
  rcases isPreirreducible_iff_isClosed_union_isClosed.1 hS.2 _ _ hxc hSx (by simp) with h | h
  · rw [IsGenericPoint, hxc.closure_eq]
    exact (Subset.antisymm h (singleton_subset_iff.2 hx)).symm
  · exact absurd (h hx).2 (by simp)

/-- S000048 has P000208. -/
@[pibase_trait]
theorem noetherianSpace : TopologicalSpace.NoetherianSpace GenericPointCofinite := by
  classical
  rw [noetherianSpace_iff_isCompact]
  intro s
  refine isCompact_of_finite_subcover fun U hU hsU ↦ ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨∅, by simp⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsU hx)
  obtain ⟨-, hfin⟩ := (isOpen_iff.1 (hU i)).resolve_left (ne_of_mem_of_not_mem' hi (by simp))
  obtain ⟨t, ht⟩ := (hfin.subset (sdiff_subset_compl s (U i))).isCompact.elim_finite_subcover U hU
    (sdiff_subset.trans hsU)
  refine ⟨insert i t, fun y hy ↦ ?_⟩
  by_cases hyi : y ∈ U i
  · exact mem_biUnion (Finset.mem_insert_self _ _) hyi
  · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 (ht ⟨hy, hyi⟩)
    exact mem_biUnion (Finset.mem_insert_of_mem hj) hyj

end PiBase.GenericPointCofinite
