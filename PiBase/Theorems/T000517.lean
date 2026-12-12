module

public import Mathlib
public import PiBase.Properties.GDeltaSpace

/-!
# T000517: Weakly locally compact ∧ $R_1$ ∧ $G_\delta$ space ⇒ First countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Weakly locally compact ∧ $R_1$ ∧ $G_\delta$ space ⇒ First countable -/
@[pibase topology T000517]
theorem firstCountableTopology_of_weaklyLocallyCompactSpace_of_r1Space_of_gDeltaSpace (X : Type*)
    [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [R1Space X] [GDeltaSpace X] :
    FirstCountableTopology X := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨K0, hK0c, hK0⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds x
  set K := closure K0
  have hKc : IsCompact K := hK0c.closure
  have hK : K ∈ 𝓝 x := mem_of_superset hK0 subset_closure
  obtain ⟨U, hUo, hU⟩ :=
    isGδ_iff_eq_iInter_nat.1 (GDeltaSpace.isGδ _ (isClosed_closure (s := {x})))
  have hxU : ∀ n, U n ∈ 𝓝 x := fun n ↦ (hUo n).mem_nhds
    (mem_iInter.1 (hU ▸ subset_closure (mem_singleton x)) n)
  choose F hF hFU using fun n ↦ (closed_nhds_basis x).mem_iff.1 (hxU n)
  let W : ℕ → Set X := fun n ↦ K ∩ ⋂ k ∈ Iic n, F k
  have hWn : ∀ n, W n ∈ 𝓝 x := fun n ↦
    inter_mem hK ((Filter.biInter_mem (Set.finite_Iic_nat n)).2 fun k _ ↦ (hF k).1)
  have hWcl : ∀ n, IsClosed (W n) := fun n ↦
    isClosed_closure.inter (isClosed_biInter fun k _ ↦ (hF k).2)
  have hWc : ∀ n, IsCompact (W n) := fun n ↦ hKc.of_isClosed_subset (hWcl n) inter_subset_left
  have hWa : Antitone W := fun m n hmn ↦ inter_subset_inter_right _
    (biInter_subset_biInter_left (Iic_subset_Iic.2 hmn))
  have hWsub : (⋂ n, W n) ⊆ closure {x} := by
    rw [hU]
    exact iInter_mono fun n ↦ (inter_subset_right.trans
      (biInter_subset_of_mem (mem_Iic.2 le_rfl))).trans (hFU n)
  have hb : (𝓝 x).HasBasis (fun _ : ℕ ↦ True) W := by
    refine ⟨fun t ↦ ⟨fun ht ↦ ?_, fun ⟨n, _, hn⟩ ↦ mem_of_superset (hWn n) hn⟩⟩
    obtain ⟨V, hVt, hVo, hxV⟩ := mem_nhds_iff.1 ht
    have hcl : closure {x} ⊆ V := fun y hy ↦
      (specializes_iff_mem_closure.2 hy).symm.mem_open hVo hxV
    obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' hWa.directed_ge hWc hWcl
      (hVo.mem_nhdsSet.2 (hWsub.trans hcl))
    exact ⟨n, trivial, hn.trans hVt⟩
  exact hb.isCountablyGenerated

end PiBase
