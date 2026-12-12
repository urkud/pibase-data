module

public import Mathlib
public import PiBase.Properties.HasCountableNetwork
public import PiBase.Properties.HasSigmaLocallyFiniteNetwork

/-!
# T000376: Has a $\sigma$-locally finite network ∧ Lindelöf ⇒ Has a countable network
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a $\sigma$-locally finite network ∧ Lindelöf ⇒ Has a countable network -/
@[pibase topology T000376]
theorem hasCountableNetwork_of_hasSigmaLocallyFiniteNetwork_of_lindelofSpace (X : Type*)
    [TopologicalSpace X] [HasSigmaLocallyFiniteNetwork X] [LindelofSpace X] :
    HasCountableNetwork X := by
  obtain ⟨𝒩, hnet, 𝒩ₙ, rfl, hlf⟩ := HasSigmaLocallyFiniteNetwork.exists_network (X := X)
  have key : ∀ n, {A ∈ 𝒩ₙ n | A.Nonempty}.Countable := by
    intro n
    have hf := hlf n
    choose U hU hUf using hf
    obtain ⟨t, htc, -, ht⟩ := isLindelof_univ.elim_nhds_subcover U (fun x _ ↦ hU x)
    refine (htc.biUnion fun x _ ↦ ((hUf x).image Subtype.val).countable).mono ?_
    rintro A ⟨hA, a, ha⟩
    obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 (ht (mem_univ a))
    exact mem_iUnion₂.2 ⟨x, hx, ⟨A, hA⟩, ⟨a, ha, hax⟩, rfl⟩
  refine ⟨⟨⋃ n, {A ∈ 𝒩ₙ n | A.Nonempty}, ?_, countable_iUnion key⟩⟩
  intro U hU x hx
  obtain ⟨A, hA, hxA, hAU⟩ := hnet U hU x hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 hA
  exact ⟨A, mem_iUnion.2 ⟨n, hn, x, hxA⟩, hxA, hAU⟩

end PiBase
