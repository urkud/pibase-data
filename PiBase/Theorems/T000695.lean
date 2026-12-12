module

public import Mathlib
public import PiBase.Properties.BasicallyDisconnectedSpace
public import PiBase.Properties.PSpace
public import PiBase.Lemmas.PSpace

/-!
# T000695: P-space ⇒ Basically disconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- P-space ⇒ Basically disconnected -/
@[pibase topology T000695]
theorem basicallyDisconnectedSpace_of_pSpace (X : Type*) [TopologicalSpace X] [PSpace X] :
    BasicallyDisconnectedSpace X := by
  refine ⟨fun f ↦ ?_⟩
  have : {x | 0 < f x} = ⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) ≤ f x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩
      exact lt_of_lt_of_le (by positivity) hn
  have hc : IsClosed {x | 0 < f x} := by
    rw [this]
    exact PSpace.isClosed_iUnion_countable fun n ↦ isClosed_le continuous_const f.continuous
  rw [hc.closure_eq]
  exact isOpen_lt continuous_const f.continuous

end PiBase
