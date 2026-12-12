module

public import Mathlib
public import PiBase.Properties.HasGDeltaPoints
public import PiBase.Properties.WellBasedSpace

/-!
# T000518: Well-based ∧ Has points $G_\delta$ ⇒ First countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Well-based ∧ Has points $G_\delta$ ⇒ First countable -/
@[pibase topology T000518]
theorem firstCountableTopology_of_wellBasedSpace_of_hasGDeltaPoints (X : Type*)
    [TopologicalSpace X] [WellBasedSpace X] [HasGDeltaPoints X] :
    FirstCountableTopology X := by
  refine ⟨fun x ↦ ?_⟩
  by_cases hx : {x} ∈ 𝓝 x
  · have h : IsOpen ({x} : Set X) := isOpen_iff_mem_nhds.2 (by simpa using hx)
    rw [(isOpen_singleton_iff_nhds_eq_pure x).1 h]
    infer_instance
  obtain ⟨B, hB, hch⟩ := WellBasedSpace.exists_basis x
  obtain ⟨U, hUo, hU⟩ := isGδ_iff_eq_iInter_nat.1 (HasGDeltaPoints.isGδ_singleton x)
  have hxU : x ∈ ⋂ n, U n := hU ▸ rfl
  have hUx : ∀ n, U n ∈ 𝓝 x := fun n ↦ (hUo n).mem_nhds (mem_iInter.1 hxU n)
  choose C hCB hCU using fun n ↦ hB.mem_iff.1 (hUx n)
  have hC : (𝓝 x).HasBasis (fun _ : ℕ ↦ True) C := by
    refine ⟨fun t ↦ ⟨fun ht ↦ ?_, fun ⟨n, _, hn⟩ ↦ mem_of_superset (hB.mem_of_mem (hCB n)) hn⟩⟩
    obtain ⟨D, hDB, hDt⟩ := hB.mem_iff.1 ht
    by_contra! hno
    have hD : D ⊆ {x} := by
      rw [hU]
      refine subset_iInter fun n ↦ ?_
      rcases hch.total hDB (hCB n) with h | h
      · exact h.trans (hCU n)
      · exact absurd (h.trans hDt) (hno n trivial)
    exact hx (mem_of_superset (hB.mem_of_mem hDB) hD)
  exact hC.isCountablyGenerated

end PiBase
