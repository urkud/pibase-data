module

public import Mathlib
public import PiBase.Properties.CorsonCompactSpace
public import PiBase.Properties.EberleinCompactSpace

/-!
# T000220: Eberlein compact ⇒ Corson compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Eberlein compact ⇒ Corson compact -/
@[pibase topology T000220]
theorem corsonCompactSpace_of_eberleinCompactSpace (X : Type*) [TopologicalSpace X]
    [EberleinCompactSpace X] :
    CorsonCompactSpace X := by
  obtain ⟨Γ, f, hf, hfin⟩ := EberleinCompactSpace.exists_embedding (X := X)
  refine ⟨Γ, f, hf, fun x ↦ ?_⟩
  have : {α | f x α ≠ 0} ⊆ ⋃ n : ℕ, {α | (1 / (n + 1 : ℝ)) ≤ |f x α|} := by
    intro α hα
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hα)
    exact mem_iUnion.2 ⟨n, hn.le⟩
  exact ((countable_iUnion fun n ↦ (hfin x _ (by positivity)).countable)).mono this


end PiBase
