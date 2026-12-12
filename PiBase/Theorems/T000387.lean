module

public import Mathlib
public import PiBase.Properties.HasCountableKNetwork
public import PiBase.Properties.HasSigmaLocallyFiniteKNetwork

/-!
# T000387: Has a $\sigma$-locally finite $k$-network ∧ Lindelöf ⇒ Has a countable $k$-network
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- In a Lindelöf space, a locally finite family of sets is countable. -/
private theorem countable_of_isLocallyFiniteFamily {X : Type*} [TopologicalSpace X]
    [LindelofSpace X]
    {𝒱 : Set (Set X)} (h : IsLocallyFiniteFamily 𝒱) : 𝒱.Countable := by
  choose t ht hfin using h
  obtain ⟨r, hr, hcov⟩ := LindelofSpace.elim_nhds_subcover t ht
  refine ((hr.biUnion fun x _ ↦ ((hfin x).image Subtype.val).countable).insert ∅).mono ?_
  intro V hV
  rcases V.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact mem_insert _ _
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ y)
  exact mem_insert_of_mem _ (mem_iUnion₂.2 ⟨x, hx, ⟨V, hV⟩, ⟨y, hy, hyx⟩, rfl⟩)

/-- Has a $\sigma$-locally finite $k$-network ∧ Lindelöf ⇒ Has a countable $k$-network -/
@[pibase topology T000387]
theorem hasCountableKNetwork_of_hasSigmaLocallyFiniteKNetwork_of_lindelofSpace (X : Type*)
    [TopologicalSpace X] [HasSigmaLocallyFiniteKNetwork X] [LindelofSpace X] :
    HasCountableKNetwork X := by
  obtain ⟨𝒩, hk, 𝒩ₙ, rfl, hlf⟩ := HasSigmaLocallyFiniteKNetwork.exists_kNetwork (X := X)
  exact ⟨_, hk, countable_iUnion fun n ↦ countable_of_isLocallyFiniteFamily (hlf n)⟩

end PiBase
