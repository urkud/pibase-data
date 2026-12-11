module

public import Mathlib
public import PiBase.Properties.CountableChainCondition
public import PiBase.Properties.WeaklyLindelofSpace

/-!
# T000129: Countable chain condition ⇒ Weakly Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable chain condition ⇒ Weakly Lindelöf -/
@[pibase topology T000129]
theorem weaklyLindelofSpace_of_countableChainCondition (X : Type*) [TopologicalSpace X]
    [CountableChainCondition X] :
    WeaklyLindelofSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  let S : Set (Set (Set X)) := {𝒲 | (∀ W ∈ 𝒲, IsOpen W ∧ W.Nonempty ∧ ∃ U ∈ 𝒰, W ⊆ U) ∧
    𝒲.PairwiseDisjoint id}
  obtain ⟨𝒲, h𝒲⟩ := zorn_subset S fun c hcS hc ↦ by
    refine ⟨⋃₀ c, ⟨?_, (pairwiseDisjoint_sUnion hc.directedOn).2 fun a ha ↦ (hcS ha).2⟩,
      fun s hs ↦ subset_sUnion_of_mem hs⟩
    rintro W ⟨a, ha, hW⟩
    exact (hcS ha).1 W hW
  obtain ⟨⟨hW, hdisj⟩, hmax⟩ := h𝒲
  choose! g hg𝒰 hWg using fun W hW' ↦ (hW W hW').2.2
  have hcount : 𝒲.Countable :=
    CountableChainCondition.countable 𝒲 (fun W h ↦ ⟨(hW W h).1, (hW W h).2.1⟩) hdisj
  refine ⟨g '' 𝒲, image_subset_iff.2 hg𝒰, hcount.image g, ?_⟩
  refine Dense.mono (sUnion_subset fun W h ↦ (hWg W h).trans (subset_sUnion_of_mem
    (mem_image_of_mem g h))) ?_
  by_contra hd
  rw [dense_iff_closure_eq] at hd
  obtain ⟨x, hx⟩ : ∃ x, x ∉ closure (⋃₀ 𝒲) := by
    by_contra h
    push Not at h
    exact hd (eq_univ_of_forall h)
  obtain ⟨U, hU, hxU⟩ := mem_sUnion.1 (h𝒰.2 ▸ mem_univ x)
  set W' := U \ closure (⋃₀ 𝒲)
  have hxW' : x ∈ W' := ⟨hxU, hx⟩
  have hW'n : W' ∉ 𝒲 := fun h ↦ hxW'.2 (subset_closure ⟨W', h, hxW'⟩)
  have hins : insert W' 𝒲 ∈ S := by
    refine ⟨forall_mem_insert.2 ⟨⟨(h𝒰.1 U hU).sdiff isClosed_closure, ⟨x, hxW'⟩, U, hU,
      sdiff_subset⟩, hW⟩, hdisj.insert fun W h _ ↦ ?_⟩
    exact disjoint_sdiff_left.mono_right ((subset_sUnion_of_mem h).trans subset_closure)
  exact hW'n (hmax hins (subset_insert _ _) (mem_insert _ _))


end PiBase
