module

public import Mathlib
public import PiBase.Properties.CountableSetsDiscrete

/-!
# T000397: Countable sets are discrete ∧ Countably compact ⇒ Finite
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable sets are discrete ∧ Countably compact ⇒ Finite -/
@[pibase topology T000397]
theorem finite_of_countableSetsDiscrete_of_countablyCompactSpace (X : Type*) [TopologicalSpace X]
    [CountableSetsDiscrete X] [CountablyCompactSpace X] :
    Finite X := by
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  let e := Infinite.natEmbedding X
  obtain ⟨a, -, ha⟩ := isCountablyCompact_iff_seq_clusterPt.1
    (CountablyCompactSpace.isCountablyCompact_univ (E := X)) (fun n ↦ e n)
    (.of_forall fun _ ↦ mem_univ _)
  let T : Set X := insert a (range e)
  have hT : T.Countable := (countable_range e).insert a
  have := CountableSetsDiscrete.discreteTopology T hT
  obtain ⟨W, hW, hWa⟩ := isOpen_induced_iff.1 (isOpen_discrete {(⟨a, mem_insert _ _⟩ : T)})
  have haW : a ∈ W := by
    have : (⟨a, mem_insert _ _⟩ : T) ∈ ((↑) : T → X) ⁻¹' W := hWa ▸ rfl
    exact this
  have hfreq := (mapClusterPt_iff_frequently.1 ha) W (hW.mem_nhds haW)
  refine Nat.frequently_atTop_iff_infinite.1 hfreq ?_
  refine Subsingleton.finite fun m hm n hn ↦ e.injective ?_
  have key : ∀ k, e k ∈ W → e k = a := fun k hk ↦ by
    have : (⟨e k, mem_insert_of_mem _ ⟨k, rfl⟩⟩ : T) ∈ ((↑) : T → X) ⁻¹' W := hk
    rw [hWa] at this
    exact congrArg Subtype.val this
  rw [key m hm, key n hn]

end PiBase
