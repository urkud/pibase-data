module

public import Mathlib
public import PiBase.Properties.AnticompactSpace
public import PiBase.Properties.CountableSetsDiscrete

/-!
# T000222: Countable sets are discrete ⇒ Anticompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable sets are discrete ⇒ Anticompact -/
@[pibase topology T000222]
theorem anticompactSpace_of_countableSetsDiscrete (X : Type*) [TopologicalSpace X]
    [CountableSetsDiscrete X] :
    AnticompactSpace X := by
  have hcl : ∀ B : Set X, B.Countable → IsClosed B := by
    intro B hB
    refine closure_subset_iff_isClosed.1 fun y hy ↦ ?_
    by_contra hyB
    have := CountableSetsDiscrete.discreteTopology (insert y B) (hB.insert y)
    have ho : IsOpen ({⟨y, mem_insert y B⟩} : Set (insert y B : Set X)) := isOpen_discrete _
    obtain ⟨U, hU, hUy⟩ := isOpen_induced_iff.1 ho
    have hyU : y ∈ U := by
      have : (⟨y, mem_insert y B⟩ : (insert y B : Set X)) ∈ Subtype.val ⁻¹' U := hUy ▸ rfl
      exact this
    obtain ⟨b, hbU, hbB⟩ := mem_closure_iff.1 hy U hU hyU
    have : (⟨b, mem_insert_of_mem y hbB⟩ : (insert y B : Set X)) ∈ Subtype.val ⁻¹' U := hbU
    rw [hUy] at this
    have hby : b = y := congrArg Subtype.val this
    exact hyB (hby ▸ hbB)
  refine ⟨fun K hK ↦ ?_⟩
  by_contra hinf
  let e := Set.Infinite.natEmbedding K hinf
  set B : Set X := range fun n ↦ (e n : X)
  have hBc : B.Countable := countable_range _
  have hBK : B ⊆ K := by rintro _ ⟨n, rfl⟩; exact (e n).2
  have hBcpt : IsCompact B := hK.of_isClosed_subset (hcl B hBc) hBK
  have := CountableSetsDiscrete.discreteTopology B hBc
  have : CompactSpace B := isCompact_iff_compactSpace.1 hBcpt
  have hfin : B.Finite := finite_coe_iff.1 (finite_of_compact_of_discrete)
  refine (infinite_range_of_injective ?_) hfin
  intro m n h
  exact e.injective (Subtype.ext h)


end PiBase
