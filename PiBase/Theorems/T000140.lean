module

public import Mathlib
public import PiBase.Properties.MengerSpace

/-!
# T000140: Menger ⇒ Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Menger ⇒ Lindelöf -/
@[pibase topology T000140]
theorem lindelofSpace_of_mengerSpace (X : Type*) [TopologicalSpace X] [MengerSpace X] :
    LindelofSpace X := by
  refine ⟨isLindelof_iff_countable_subcover.2 fun {ι} U hU hcov ↦ ?_⟩
  obtain ⟨𝒱, h𝒱, hW⟩ := MengerSpace.selection (fun _ ↦ range U) fun _ ↦
    ⟨forall_mem_range.2 hU, by simpa [sUnion_range, ← univ_subset_iff] using hcov⟩
  have hWU : ⋃ n, 𝒱 n ⊆ range U := iUnion_subset fun n ↦ (h𝒱 n).1
  choose g hg using fun V : ⋃ n, 𝒱 n ↦ hWU V.2
  have : Countable (⋃ n, 𝒱 n) := (countable_iUnion fun n ↦ (h𝒱 n).2.countable).to_subtype
  refine ⟨range g, countable_range g, fun x _ ↦ ?_⟩
  have hx : x ∈ ⋃₀ (⋃ n, 𝒱 n) := hW.2.symm ▸ mem_univ x
  obtain ⟨V, hV, hxV⟩ := hx
  exact mem_biUnion (mem_range_self ⟨V, hV⟩) (by rw [hg]; exact hxV)

end PiBase
