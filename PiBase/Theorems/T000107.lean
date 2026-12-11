module

public import Mathlib
public import PiBase.Properties.MetaLindelofSpace

/-!
# T000107: Countably compact ∧ Meta-Lindelöf ⇒ Compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countably compact ∧ Meta-Lindelöf ⇒ Compact -/
@[pibase topology T000107]
theorem compactSpace_of_countablyCompactSpace_of_metaLindelofSpace (X : Type*)
    [TopologicalSpace X] [CountablyCompactSpace X] [MetaLindelofSpace X] :
    CompactSpace X := by
  classical
  refine ⟨isCompact_of_finite_subcover fun {ι} U hUo hcov ↦ ?_⟩
  obtain ⟨𝒱, ⟨h𝒱o, h𝒱⟩, hr, hpc⟩ := MetaLindelofSpace.exists_refinement (range U)
    ⟨forall_mem_range.2 hUo, univ_subset_iff.1 (hcov.trans (sUnion_range U).ge)⟩
  -- a maximal set meeting each member of `𝒱` in at most one point
  let S : Set (Set X) := {D | ∀ V ∈ 𝒱, (V ∩ D).Subsingleton}
  obtain ⟨D, hDS, hmax⟩ := zorn_subset S fun c hcS hc ↦ by
    refine ⟨⋃₀ c, fun V hV x ⟨hxV, hx⟩ y ⟨hyV, hy⟩ ↦ ?_, fun s hs ↦ subset_sUnion_of_mem hs⟩
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    obtain ⟨d, hd, had, hbd⟩ := hc.directedOn a ha b hb
    exact hcS hd V hV ⟨hxV, had hxa⟩ ⟨hyV, hbd hyb⟩
  -- every point lies in a member of `𝒱` meeting `D`
  have hcovD : ∀ x, ∃ V ∈ 𝒱, x ∈ V ∧ (V ∩ D).Nonempty := by
    intro x
    by_contra! h
    have hins : insert x D ∈ S := by
      intro V hV
      by_cases hxV : x ∈ V
      · refine Subsingleton.anti (subsingleton_singleton (a := x)) ?_
        rintro y ⟨hyV, rfl | hyD⟩
        · rfl
        · exact absurd ⟨y, hyV, hyD⟩ (not_nonempty_iff_eq_empty.2 (h V hV hxV))
      · refine (hDS V hV).anti ?_
        rintro y ⟨hyV, rfl | hyD⟩
        exacts [absurd hyV hxV, ⟨hyV, hyD⟩]
    have hxD : x ∈ D := hmax hins (subset_insert _ _) (mem_insert _ _)
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 (h𝒱 ▸ mem_univ x)
    exact (not_nonempty_iff_eq_empty.2 (h V hV hxV)) ⟨x, hxV, hxD⟩
  -- `D` is finite
  have hDf : D.Finite := by
    by_contra hD
    let e := Set.Infinite.natEmbedding D hD
    obtain ⟨a, -, ha⟩ := isCountablyCompact_iff_seq_clusterPt.1
      (CountablyCompactSpace.isCountablyCompact_univ (E := X)) (fun n ↦ (e n : X))
      (.of_forall fun _ ↦ mem_univ _)
    obtain ⟨V, hV, haV, -⟩ := hcovD a
    have hfreq := (mapClusterPt_iff_frequently.1 ha) V ((h𝒱o V hV).mem_nhds haV)
    refine Nat.frequently_atTop_iff_infinite.1 hfreq ?_
    refine Subsingleton.finite fun m hm n hn ↦ e.injective (Subtype.ext ?_)
    exact hDS V hV ⟨hm, (e m).2⟩ ⟨hn, (e n).2⟩
  -- countably many members of `𝒱` meet `D`, and they cover `X`
  let 𝒲 := {V ∈ 𝒱 | (V ∩ D).Nonempty}
  have h𝒲c : 𝒲.Countable := by
    refine (hDf.countable.biUnion fun d _ ↦ hpc d).mono ?_
    rintro V ⟨hV, d, hdV, hdD⟩
    exact mem_biUnion hdD ⟨hV, hdV⟩
  obtain ⟨t, ht𝒲, htf, htcov⟩ :=
    (CountablyCompactSpace.isCountablyCompact_univ (E := X)).elim_finite_subcover_image
      (U := id) h𝒲c (fun V hV ↦ h𝒱o V hV.1) fun x _ ↦ by
        obtain ⟨V, hV, hxV, hVD⟩ := hcovD x
        exact mem_biUnion (x := V) ⟨hV, hVD⟩ hxV
  have : Fintype t := htf.fintype
  have hti : ∀ V : t, ∃ j, (V : Set X) ⊆ U j := fun V ↦ by
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hr V (ht𝒲 V.2).1
    exact ⟨j, hj⟩
  choose i hi using hti
  refine ⟨Finset.univ.image i, fun x hx ↦ ?_⟩
  obtain ⟨V, hVt, hxV⟩ := mem_iUnion₂.1 (htcov hx)
  exact mem_iUnion₂.2 ⟨i ⟨V, hVt⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi _ hxV⟩


end PiBase
