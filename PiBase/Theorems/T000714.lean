module

public import Mathlib
public import PiBase.Properties.DevelopableSpace

/-!
# T000714: Lindelöf ∧ Developable ⇒ Second countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Lindelöf ∧ Developable ⇒ Second countable -/
@[pibase topology T000714]
theorem secondCountableTopology_of_lindelofSpace_of_developableSpace (X : Type*)
    [TopologicalSpace X] [LindelofSpace X] [DevelopableSpace X] :
    SecondCountableTopology X := by
  obtain ⟨𝒰, hcov, hbasis⟩ := DevelopableSpace.exists_development (X := X)
  have hsub : ∀ n, ∃ r : Set (𝒰 n), r.Countable ∧ (univ : Set X) ⊆ ⋃ i ∈ r, (i : Set X) := by
    intro n
    refine isLindelof_univ.elim_countable_subcover (fun i : 𝒰 n => (i : Set X))
      (fun i => (hcov n).1 i i.2) ?_
    intro x _
    obtain ⟨U, hU, hxU⟩ := (show x ∈ ⋃₀ 𝒰 n by rw [(hcov n).2]; exact mem_univ _)
    exact mem_iUnion.2 ⟨⟨U, hU⟩, hxU⟩
  choose r hrc hr using hsub
  let B : Set (Set X) := ⋃ n, (fun i : 𝒰 n => (i : Set X)) '' r n
  have hB : B.Countable := countable_iUnion fun n => (hrc n).image _
  have hbasis' : IsTopologicalBasis B := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ hs
      obtain ⟨n, ⟨i, -, rfl⟩⟩ := mem_iUnion.1 hs
      exact (hcov n).1 i i.2
    · intro x W hxW hW
      obtain ⟨n, -, hn⟩ := (hbasis x).mem_iff.1 (hW.mem_nhds hxW)
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hr n (mem_univ x))
      exact ⟨i, mem_iUnion.2 ⟨n, i, hi, rfl⟩, hxi, fun z hz => hn ⟨i, ⟨i.2, hxi⟩, hz⟩⟩
  exact hbasis'.secondCountableTopology hB

end PiBase
