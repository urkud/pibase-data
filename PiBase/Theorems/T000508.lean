module

public import Mathlib
public import PiBase.Lemmas.Lindelof
public import PiBase.Properties.HasGDeltaPoints
public import PiBase.Properties.ScatteredSpace

/-!
# T000508: Regular ∧ Lindelöf ∧ Scattered ∧ Has points $G_\delta$ ⇒ Countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Regular ∧ Lindelöf ∧ Scattered ∧ Has points $G_\delta$ ⇒ Countable -/
@[pibase topology T000508]
theorem countable_of_regularSpace_of_lindelofSpace_of_scatteredSpace_of_hasGDeltaPoints
    (X : Type*) [TopologicalSpace X] [RegularSpace X] [LindelofSpace X] [ScatteredSpace X]
    [HasGDeltaPoints X] :
    Countable X := by
  by_contra hX
  rw [← countable_univ_iff] at hX
  set C : Set X := {x | ∀ U ∈ 𝓝 x, ¬U.Countable} with hCdef
  have hC : C.Nonempty := by
    by_contra h
    refine hX (IsLindelof.countable_of_countable_nhds isLindelof_univ fun x _ ↦ ?_)
    by_contra hx
    push Not at hx
    exact h ⟨x, hx⟩
  obtain ⟨x, hxC, U, hU, hUC⟩ := ScatteredSpace.exists_isolated C hC
  have hxU : x ∈ U := (hUC.symm ▸ mem_singleton x : x ∈ U ∩ C).1
  obtain ⟨G, hGo, hG⟩ := (HasGDeltaPoints.isGδ_singleton x).eq_iInter_nat
  have hxG : ∀ n, U ∩ G n ∈ 𝓝 x := fun n ↦ (hU.inter (hGo n)).mem_nhds
    ⟨hxU, mem_iInter.mp (hG ▸ mem_singleton x : x ∈ ⋂ n, G n) n⟩
  choose W hW hWc hWsub using fun n ↦ exists_mem_nhds_isClosed_subset (hxG n)
  have hcount : ∀ n, (W 0 \ interior (W n)).Countable := by
    intro n
    refine IsLindelof.countable_of_countable_nhds
      ((hWc 0).sdiff isOpen_interior).isLindelof fun y hy ↦ ?_
    by_contra h
    push Not at h
    have : y ∈ U ∩ C := ⟨(hWsub 0 hy.1).1, h⟩
    rw [hUC, mem_singleton_iff] at this
    exact hy.2 (this ▸ mem_interior_iff_mem_nhds.mpr (hW n))
  have hsub : W 0 ⊆ {x} ∪ ⋃ n, (W 0 \ interior (W n)) := by
    intro y hy
    by_cases hyx : y = x
    · exact Or.inl hyx
    · right
      have : y ∉ ⋂ n, G n := hG ▸ hyx
      rw [mem_iInter] at this
      push Not at this
      obtain ⟨n, hn⟩ := this
      exact mem_iUnion.mpr ⟨n, hy, fun h ↦ hn (hWsub n (interior_subset h)).2⟩
  exact hxC (W 0) (hW 0) (((countable_singleton x).union (countable_iUnion hcount)).mono hsub)

end PiBase
