module

public import Mathlib
public import PiBase.Properties.CollectionwiseNormalSpace
public import PiBase.Properties.UltraconnectedSpace

/-!
# T000072: Ultraconnected ⇒ Collectionwise normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultraconnected ⇒ Collectionwise normal -/
@[pibase topology T000072]
theorem collectionwiseNormalSpace_of_ultraconnectedSpace (X : Type*) [TopologicalSpace X]
    [UltraconnectedSpace X] :
    CollectionwiseNormalSpace X := by
  refine ⟨fun ι F hF hd ↦ ?_⟩
  classical
  have key : ∀ i j, (F i).Nonempty → (F j).Nonempty → i = j := by
    intro i j hi hj
    obtain ⟨z, hzi, hzj⟩ := UltraconnectedSpace.inter_nonempty _ _ (hF i) (hF j) hi hj
    obtain ⟨U, hU, hs⟩ := hd z
    exact hs ⟨z, hzi, mem_of_mem_nhds hU⟩ ⟨z, hzj, mem_of_mem_nhds hU⟩
  refine ⟨fun i ↦ if (F i).Nonempty then univ else ∅, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · exact ⟨isOpen_univ, subset_univ _⟩
    · exact ⟨isOpen_empty, (not_nonempty_iff_eq_empty.1 h).le⟩
  · dsimp only
    split_ifs with hi hj hj
    · exact absurd (key i j hi hj) hij
    all_goals simp

end PiBase
