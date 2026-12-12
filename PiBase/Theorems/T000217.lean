module

public import Mathlib
public import PiBase.Properties.CountablyTightSpace
public import PiBase.Properties.WellBasedSpace

/-!
# T000217: Countably tight ∧ Well-based ⇒ First countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countably tight ∧ Well-based ⇒ First countable -/
@[pibase topology T000217]
theorem firstCountableTopology_of_countablyTightSpace_of_wellBasedSpace (X : Type*)
    [TopologicalSpace X] [CountablyTightSpace X] [WellBasedSpace X] :
    FirstCountableTopology X := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨B, hB, hch⟩ := WellBasedSpace.exists_basis x
  by_cases hx : x ∈ closure (⋂₀ B)ᶜ
  · obtain ⟨D, hDA, hDc, hxD⟩ := CountablyTightSpace.exists_countable _ x hx
    have : ∀ d ∈ D, ∃ b ∈ B, d ∉ b := fun d hd ↦ by
      simpa [mem_sInter] using hDA hd
    choose! U hUB hdU using this
    have hbasis : (𝓝 x).HasBasis (· ∈ D) U := hB.to_hasBasis (fun b hb ↦ ?_)
      fun d hd ↦ ⟨U d, hUB d hd, subset_rfl⟩
    · exact (⟨hbasis, hDc⟩ : (𝓝 x).HasCountableBasis (· ∈ D) U).isCountablyGenerated
    · by_contra! H
      have hsub : ∀ d ∈ D, b ⊆ U d := fun d hd ↦
        (hch.total hb (hUB d hd)).resolve_right (H d hd)
      obtain ⟨d, hdb, hdD⟩ := mem_closure_iff_nhds.1 hxD b (hB.mem_of_mem hb)
      exact hdU d hdD (hsub d hdD hdb)
  · obtain ⟨V, hVo, hxV, hVA⟩ : ∃ V, IsOpen V ∧ x ∈ V ∧ V ∩ (⋂₀ B)ᶜ = ∅ := by
      rw [mem_closure_iff] at hx
      push Not at hx
      obtain ⟨V, hVo, hxV, hV⟩ := hx
      exact ⟨V, hVo, hxV, hV⟩
    have : 𝓝 x = 𝓟 V := by
      refine le_antisymm (le_principal_iff.2 (hVo.mem_nhds hxV)) (hB.ge_iff.2 fun b hb ↦ ?_)
      refine mem_principal.2 fun y hy ↦ ?_
      by_contra hyb
      exact (eq_empty_iff_forall_notMem.1 hVA) y ⟨hy, fun h ↦ hyb (h b hb)⟩
    rw [this]
    infer_instance


end PiBase
