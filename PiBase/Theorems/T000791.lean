module

public import Mathlib
public import PiBase.Properties.HasGDeltaPoints

/-!
# T000791: Countably compact ∧ $T_3$ ∧ Has points $G_\delta$ ⇒ First countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countably compact ∧ $T_3$ ∧ Has points $G_\delta$ ⇒ First countable -/
@[pibase topology T000791]
theorem firstCountableTopology_of_countablyCompactSpace_of_t3Space_of_hasGDeltaPoints (X : Type*)
    [TopologicalSpace X] [CountablyCompactSpace X] [T3Space X] [HasGDeltaPoints X] :
    FirstCountableTopology X := by
  refine ⟨fun x => ?_⟩
  obtain ⟨f, hfo, hf⟩ := isGδ_iff_eq_iInter_nat.1 (HasGDeltaPoints.isGδ_singleton x)
  have hxf : ∀ n, x ∈ f n := fun n => by
    have : x ∈ ⋂ n, f n := hf ▸ mem_singleton x
    exact mem_iInter.1 this n
  have hC : ∀ n, ∃ C ∈ 𝓝 x, IsClosed C ∧ C ⊆ f n := fun n =>
    exists_mem_nhds_isClosed_subset ((hfo n).mem_nhds (hxf n))
  choose C hCn hCc hCf using hC
  have hb : (𝓝 x).HasBasis (fun _ : Finset ℕ => True) (fun t => ⋂ i ∈ t, C i) := by
    refine ⟨fun U => ⟨fun hU => ?_, fun ⟨t, _, ht⟩ => ?_⟩⟩
    · obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
      have hcov : Vᶜ ⊆ ⋃ i, (C i)ᶜ := by
        intro z hz
        have hzx : z ≠ x := fun h => hz (h ▸ hxV)
        have : z ∉ ⋂ n, f n := by
          rw [← hf]; exact hzx
        obtain ⟨n, hn⟩ := mem_iUnion.1 (by simpa using this : z ∈ ⋃ n, (f n)ᶜ)
        exact mem_iUnion.2 ⟨n, fun hc => hn (hCf n hc)⟩
      obtain ⟨t, ht⟩ := (hVo.isClosed_compl.isCountablyCompact (E := X)).elim_finite_subcover
        (fun i => (hCc i).isOpen_compl) hcov
      refine ⟨t, trivial, ?_⟩
      intro z hz
      refine hVU ?_
      by_contra hzV
      obtain ⟨i, hi, hzi⟩ := by simpa using ht hzV
      exact hzi (mem_iInter₂.1 hz i hi)
    · exact mem_of_superset ((biInter_finset_mem t).2 fun i _ => hCn i) ht
  exact hb.isCountablyGenerated

end PiBase
