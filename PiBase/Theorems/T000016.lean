module

public import Mathlib
public import PiBase.Properties.CountablyMetacompactSpace
public import PiBase.Properties.SubmetacompactSpace

/-!
# T000016: Submetacompact ⇒ Countably metacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Submetacompact ⇒ Countably metacompact -/
@[pibase topology T000016]
theorem countablyMetacompactSpace_of_submetacompactSpace (X : Type*) [TopologicalSpace X]
    [SubmetacompactSpace X] :
    CountablyMetacompactSpace X := by
  refine ⟨fun 𝒰 h𝒰 hc ↦ ?_⟩
  rcases 𝒰.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, h𝒰, fun V hV ↦ hV.elim, fun x ↦ by simp⟩
  obtain ⟨u, rfl⟩ := hc.exists_eq_range hne
  obtain ⟨𝒱, h𝒱, hθ⟩ := SubmetacompactSpace.exists_seq _ h𝒰
  set W := accumulate u
  have hWcov : ∀ x, ∃ k, x ∈ W k := fun x ↦ by
    obtain ⟨_, ⟨j, rfl⟩, hx⟩ := mem_sUnion.1 (h𝒰.2.symm ▸ mem_univ x)
    exact ⟨j, subset_accumulate hx⟩
  -- `S n k` is the union of the members of `𝒱 n` not contained in `W k`
  let S : ℕ → ℕ → Set X := fun n k ↦ ⋃₀ {V ∈ 𝒱 n | ¬V ⊆ W k}
  -- a point lies in `T k` only for `k` bounded in terms of an `n` that is good for it;
  -- the refinement is `{u j ∩ T k | j ≤ k}`
  let T : ℕ → Set X := fun k ↦ ⋂ n ∈ Finset.range k, ⋂ i ∈ Finset.range k, S n i
  have hS : ∀ n k, IsOpen (S n k) := fun n k ↦ isOpen_sUnion fun V hV ↦ (h𝒱 n).1.1 V hV.1
  have hT : ∀ k, IsOpen (T k) := fun k ↦
    isOpen_biInter_finset fun n _ ↦ isOpen_biInter_finset fun i _ ↦ hS n i
  have hmemS : ∀ n k x, x ∉ W k → x ∈ S n k := by
    intro n k x hx
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 ((h𝒱 n).1.2.symm ▸ mem_univ x)
    exact ⟨V, ⟨hV, fun h ↦ hx (h hxV)⟩, hxV⟩
  refine ⟨(fun p : ℕ × ℕ ↦ u p.1 ∩ T p.2) '' {p | p.1 ≤ p.2}, ⟨?_, ?_⟩, ?_, fun x ↦ ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    exact (h𝒰.1 _ (mem_range_self _)).inter (hT _)
  · refine eq_univ_of_forall fun x ↦ ?_
    classical
    have hex := hWcov x
    obtain ⟨j, hjk, hxj⟩ : ∃ j ≤ Nat.find hex, x ∈ u j := by
      simpa [W, mem_accumulate] using Nat.find_spec hex
    refine ⟨_, ⟨(j, Nat.find hex), hjk, rfl⟩, hxj, ?_⟩
    simp only [T, mem_iInter₂, Finset.mem_range]
    intro n hn i hi
    exact hmemS n i x (Nat.find_min hex hi)
  · rintro _ ⟨p, -, rfl⟩
    exact ⟨u p.1, mem_range_self _, inter_subset_left⟩
  · obtain ⟨n, hn⟩ := hθ x
    have hev : ∀ᶠ k in atTop, ∀ V ∈ {V ∈ 𝒱 n | x ∈ V}, V ⊆ W k := by
      refine (eventually_all_finite hn).2 fun V hV ↦ ?_
      obtain ⟨_, ⟨j, rfl⟩, hVj⟩ := (h𝒱 n).2 V hV.1
      exact eventually_atTop.2 ⟨j, fun k hk ↦
        hVj.trans (subset_accumulate.trans (monotone_accumulate hk))⟩
    obtain ⟨K, hK⟩ := eventually_atTop.1 hev
    have hxT : ∀ k, x ∈ T k → k ≤ max n K := by
      intro k hk
      by_contra! hlt
      simp only [T, mem_iInter₂, Finset.mem_range] at hk
      obtain ⟨V, ⟨hV, hVW⟩, hxV⟩ := hk n (by omega) K (by omega)
      exact hVW (hK K le_rfl V ⟨hV, hxV⟩)
    refine (((finite_Iic (max n K)).prod (finite_Iic (max n K))).image
      (fun p : ℕ × ℕ ↦ u p.1 ∩ T p.2)).subset ?_
    rintro _ ⟨⟨p, hp, rfl⟩, hx⟩
    exact ⟨p, ⟨le_trans hp (hxT _ hx.2), hxT _ hx.2⟩, rfl⟩

end PiBase
