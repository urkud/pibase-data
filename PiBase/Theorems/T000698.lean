module

public import Mathlib
public import PiBase.Properties.ParaLindelofSpace
public import PiBase.Lemmas.ConnectedCover

/-!
# T000698: Weakly locally compact ∧ Para-Lindelöf ∧ Connected ⇒ Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Weakly locally compact ∧ Para-Lindelöf ∧ Connected ⇒ Lindelöf -/
@[pibase topology T000698]
theorem lindelofSpace_of_weaklyLocallyCompactSpace_of_paraLindelofSpace_of_preconnectedSpace
    (X : Type*) [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [ParaLindelofSpace X]
    [PreconnectedSpace X] :
    LindelofSpace X := by
  refine ⟨?_⟩
  refine isLindelof_iff_countable_subcover.2 fun {ι} U hUo hcov ↦ ?_
  let 𝒰 : Set (Set X) := {W | IsOpen W ∧ (∃ K, IsCompact K ∧ W ⊆ K) ∧ ∃ i, W ⊆ U i}
  have h𝒰 : IsOpenSetCover 𝒰 := by
    refine ⟨fun W hW ↦ hW.1, eq_univ_of_forall fun x ↦ ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (mem_univ x))
    obtain ⟨K, hK, hKx⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds x
    refine ⟨U i ∩ interior K, ⟨(hUo i).inter isOpen_interior,
      ⟨K, hK, inter_subset_right.trans interior_subset⟩, i, inter_subset_left⟩,
      hi, mem_interior_iff_mem_nhds.2 hKx⟩
  obtain ⟨𝒱, ⟨h𝒱o, h𝒱c⟩, href, hloc⟩ := ParaLindelofSpace.exists_refinement 𝒰 h𝒰
  have hcount : 𝒱.Countable := by
    refine countable_of_isOpen_cover_of_preconnectedSpace h𝒱o h𝒱c fun V hV ↦ ?_
    obtain ⟨W, ⟨_, ⟨K, hK, hWK⟩, _⟩, hVW⟩ := href V hV
    choose N hN hNc using hloc
    obtain ⟨t, -, htK⟩ := hK.elim_nhds_subcover N fun x _ ↦ hN x
    refine (t.countable_toSet.biUnion fun x _ ↦ hNc x).mono ?_
    rintro W' ⟨hW', y, hyV, hyW'⟩
    have hyK : y ∈ K := hWK (hVW hyV)
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (htK hyK)
    exact mem_biUnion hx ⟨hW', y, hyW', hyx⟩
  have : ∀ V : 𝒱, ∃ i, V.1 ⊆ U i := by
    rintro ⟨V, hV⟩
    obtain ⟨W, ⟨_, _, i, hWi⟩, hVW⟩ := href V hV
    exact ⟨i, hVW.trans hWi⟩
  choose f hf using this
  refine ⟨range f, haveI := hcount.to_subtype; countable_range f, fun x _ ↦ ?_⟩
  obtain ⟨V, hV, hxV⟩ : x ∈ ⋃₀ 𝒱 := by rw [h𝒱c]; trivial
  exact mem_biUnion (mem_range_self (⟨V, hV⟩ : 𝒱)) (hf ⟨V, hV⟩ hxV)

end PiBase
