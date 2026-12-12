module

public import Mathlib
public import PiBase.Properties.HasCountableKNetwork

/-!
# T000271: Second countable ⇒ Has a countable $k$-network
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Second countable ⇒ Has a countable $k$-network -/
@[pibase topology T000271]
theorem hasCountableKNetwork_of_secondCountableTopology (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] :
    HasCountableKNetwork X := by
  refine ⟨⟨countableBasis X, fun K U hK hU hKU => ?_, countable_countableBasis X⟩⟩
  have hb := isBasis_countableBasis X
  have hcov : K ⊆ ⋃ B ∈ {B ∈ countableBasis X | B ⊆ U}, id B := by
    intro x hx
    obtain ⟨B, hB, hxB, hBU⟩ := hb.exists_subset_of_mem_open (hKU hx) hU
    exact mem_biUnion ⟨hB, hBU⟩ hxB
  obtain ⟨𝒩', h𝒩'sub, h𝒩'fin, hK𝒩'⟩ :=
    hK.elim_finite_subcover_image (fun B (hB : _ ∧ _) => hb.isOpen hB.1) hcov
  refine ⟨𝒩', fun B hB => (h𝒩'sub hB).1, h𝒩'fin, ?_, ?_⟩
  · simpa [sUnion_eq_biUnion] using hK𝒩'
  · exact sUnion_subset fun B hB => (h𝒩'sub hB).2

end PiBase
