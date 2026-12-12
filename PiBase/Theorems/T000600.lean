module

public import Mathlib
public import PiBase.Properties.HasPointWithUniqueNeighborhood

/-!
# T000600: Has a point with a unique neighborhood ⇒ Sequentially compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a point with a unique neighborhood ⇒ Sequentially compact -/
@[pibase topology T000600]
theorem seqCompactSpace_of_hasPointWithUniqueNeighborhood (X : Type*) [TopologicalSpace X]
    [HasPointWithUniqueNeighborhood X] :
    SeqCompactSpace X := by
  obtain ⟨p, hp⟩ := HasPointWithUniqueNeighborhood.exists_nhds_eq_top (X := X)
  refine ⟨fun u _ => ⟨p, mem_univ _, id, strictMono_id, ?_⟩⟩
  rw [hp]; exact le_top

end PiBase
