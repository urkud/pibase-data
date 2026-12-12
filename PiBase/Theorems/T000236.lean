module

public import Mathlib
public import PiBase.Properties.CountablyTightSpace
public import PiBase.Properties.GOSpace

/-!
# T000236: GO-space ∧ Countably tight ⇒ First countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- GO-space ∧ Countably tight ⇒ First countable -/
@[pibase topology T000236]
theorem firstCountableTopology_of_goSpace_of_countablyTightSpace (X : Type*) [TopologicalSpace X]
    [GOSpace X] [CountablyTightSpace X] :
    FirstCountableTopology X := by
  obtain ⟨_, hb⟩ := GOSpace.exists_order (X := X)
  have hIoi : ∀ d : X, IsOpen (Ioi d) := fun d ↦ isOpen_iff_mem_nhds.2 fun y (hy : d < y) ↦ by
    obtain ⟨N, ⟨hN, hNc⟩, hNd⟩ := (hb y).mem_iff.1 (isOpen_compl_singleton.mem_nhds hy.ne')
    refine mem_of_superset hN fun z hz ↦ ?_
    by_contra hzd
    exact hNd (hNc.out hz (mem_of_mem_nhds hN) ⟨not_lt.1 hzd, hy.le⟩) rfl
  have hIio : ∀ d : X, IsOpen (Iio d) := fun d ↦ isOpen_iff_mem_nhds.2 fun y (hy : y < d) ↦ by
    obtain ⟨N, ⟨hN, hNc⟩, hNd⟩ := (hb y).mem_iff.1 (isOpen_compl_singleton.mem_nhds hy.ne)
    refine mem_of_superset hN fun z hz ↦ ?_
    by_contra hzd
    exact hNd (hNc.out (mem_of_mem_nhds hN) hz ⟨hy.le, not_lt.1 hzd⟩) rfl
  refine ⟨fun x ↦ ?_⟩
  have hL : ∃ F : Filter X, F.IsCountablyGenerated ∧ 𝓝 x ≤ F ∧
      ∀ N ∈ 𝓝 x, N.OrdConnected → ∃ A ∈ F, ∀ y ∈ A, y ≤ x → y ∈ N := by
    by_cases hx : x ∈ closure (Iio x)
    · obtain ⟨D, hDs, hDc, hxD⟩ := CountablyTightSpace.exists_countable _ x hx
      have := hDc.to_subtype
      refine ⟨⨅ d : D, 𝓟 (Ioi (d : X)), inferInstance,
        le_iInf fun d ↦ le_principal_iff.2 ((hIoi d).mem_nhds (hDs d.2)), fun N hN hNc ↦ ?_⟩
      obtain ⟨d, hdN, hdD⟩ := mem_closure_iff_nhds.1 hxD N hN
      exact ⟨Ioi d, mem_iInf_of_mem ⟨d, hdD⟩ (mem_principal_self _),
        fun y hy hyx ↦ hNc.out hdN (mem_of_mem_nhds hN) ⟨le_of_lt hy, hyx⟩⟩
    · refine ⟨𝓟 (closure (Iio x))ᶜ, inferInstance,
        le_principal_iff.2 (isClosed_closure.isOpen_compl.mem_nhds hx),
        fun N hN _ ↦ ⟨_, mem_principal_self _, fun y hy hyx ↦ ?_⟩⟩
      rcases hyx.lt_or_eq with h | rfl
      · exact absurd (subset_closure h) hy
      · exact mem_of_mem_nhds hN
  have hR : ∃ F : Filter X, F.IsCountablyGenerated ∧ 𝓝 x ≤ F ∧
      ∀ N ∈ 𝓝 x, N.OrdConnected → ∃ A ∈ F, ∀ y ∈ A, x ≤ y → y ∈ N := by
    by_cases hx : x ∈ closure (Ioi x)
    · obtain ⟨D, hDs, hDc, hxD⟩ := CountablyTightSpace.exists_countable _ x hx
      have := hDc.to_subtype
      refine ⟨⨅ d : D, 𝓟 (Iio (d : X)), inferInstance,
        le_iInf fun d ↦ le_principal_iff.2 ((hIio d).mem_nhds (hDs d.2)), fun N hN hNc ↦ ?_⟩
      obtain ⟨d, hdN, hdD⟩ := mem_closure_iff_nhds.1 hxD N hN
      exact ⟨Iio d, mem_iInf_of_mem ⟨d, hdD⟩ (mem_principal_self _),
        fun y hy hyx ↦ hNc.out (mem_of_mem_nhds hN) hdN ⟨hyx, le_of_lt hy⟩⟩
    · refine ⟨𝓟 (closure (Ioi x))ᶜ, inferInstance,
        le_principal_iff.2 (isClosed_closure.isOpen_compl.mem_nhds hx),
        fun N hN _ ↦ ⟨_, mem_principal_self _, fun y hy hyx ↦ ?_⟩⟩
      rcases hyx.lt_or_eq with h | rfl
      · exact absurd (subset_closure h) hy
      · exact mem_of_mem_nhds hN
  obtain ⟨FL, _, hFL, hL⟩ := hL
  obtain ⟨FR, _, hFR, hR⟩ := hR
  have : 𝓝 x = FL ⊓ FR := le_antisymm (le_inf hFL hFR) ((hb x).ge_iff.2 fun N ⟨hN, hNc⟩ ↦ by
    obtain ⟨A, hA, hA'⟩ := hL N hN hNc
    obtain ⟨B, hB, hB'⟩ := hR N hN hNc
    exact mem_inf_of_inter hA hB fun y hy ↦ (le_total y x).elim (hA' y hy.1) (hB' y hy.2))
  rw [this]
  infer_instance

end PiBase
