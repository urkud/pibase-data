module

public import Mathlib
public import PiBase.Properties.HasCountableNetwork

/-!
# T000260: Has a countable network ⇒ Hereditarily Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a countable network ⇒ Hereditarily Lindelöf -/
@[pibase topology T000260]
theorem hereditarilyLindelofSpace_of_hasCountableNetwork (X : Type*) [TopologicalSpace X]
    [HasCountableNetwork X] :
    HereditarilyLindelofSpace X := by
  obtain ⟨𝒩, h𝒩, hc⟩ := HasCountableNetwork.exists_network (X := X)
  refine .of_forall_isOpen fun s _ => isLindelof_of_countable_subcover fun {ι} U hUo hsU => ?_
  have h : ∀ A : {A ∈ 𝒩 | ∃ i, A ⊆ U i}, ∃ i, (A : Set X) ⊆ U i := fun A => A.2.2
  choose f hf using h
  have : Countable {A ∈ 𝒩 | ∃ i, A ⊆ U i} := (hc.mono (sep_subset _ _)).to_subtype
  refine ⟨range f, countable_range f, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsU hx)
  obtain ⟨A, hA, hxA, hAU⟩ := h𝒩 _ (hUo i) x hi
  exact mem_biUnion (mem_range_self ⟨A, hA, i, hAU⟩) (hf _ hxA)

end PiBase
