module

public import Mathlib
public import PiBase.Properties.CountableSetsDiscrete
public import PiBase.Properties.StronglyKCSpace
public import PiBase.Theorems.T000221

/-!
# T000793: Countable sets are discrete ⇒ Strongly KC
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable sets are discrete ⇒ Strongly KC -/
@[pibase topology T000793]
theorem stronglyKCSpace_of_countableSetsDiscrete (X : Type*) [TopologicalSpace X]
    [CountableSetsDiscrete X] :
    StronglyKCSpace X := by
  refine ⟨fun K hK => ?_⟩
  have := t1Space_of_countableSetsDiscrete X
  suffices hfin : K.Finite from hfin.isClosed
  by_contra hinf
  let e := Set.Infinite.natEmbedding K hinf
  obtain ⟨a, haK, ha⟩ := hK.seq_clusterPt (fun n ↦ (e n : X)) (.of_forall fun n ↦ (e n).2)
  let T : Set X := insert a (range fun n ↦ (e n : X))
  have hT : T.Countable := (countable_range _).insert a
  have := CountableSetsDiscrete.discreteTopology T hT
  obtain ⟨W, hW, hWa⟩ := isOpen_induced_iff.1 (isOpen_discrete {(⟨a, mem_insert _ _⟩ : T)})
  have haW : a ∈ W := by
    have : (⟨a, mem_insert _ _⟩ : T) ∈ ((↑) : T → X) ⁻¹' W := hWa ▸ rfl
    exact this
  have hfreq := (mapClusterPt_iff_frequently.1 ha) W (hW.mem_nhds haW)
  refine Nat.frequently_atTop_iff_infinite.1 hfreq ?_
  refine Subsingleton.finite fun m hm n hn ↦ ?_
  have key : ∀ k, (e k : X) ∈ W → (e k : X) = a := fun k hk ↦ by
    have : (⟨e k, mem_insert_of_mem _ ⟨k, rfl⟩⟩ : T) ∈ ((↑) : T → X) ⁻¹' W := hk
    rw [hWa] at this
    exact congrArg Subtype.val this
  exact e.injective (Subtype.ext ((key m hm).trans (key n hn).symm))

end PiBase
