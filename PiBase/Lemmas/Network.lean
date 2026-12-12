module

public import Mathlib
public import PiBase.Properties.Common

/-!
# Lemmas about networks and σ-families
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

variable {X : Type*} [TopologicalSpace X]

/-- A $k$-network is a network. -/
lemma IsKNetwork.isNetwork {𝒩 : Set (Set X)} (h : IsKNetwork 𝒩) : IsNetwork 𝒩 := by
  intro U hU x hx
  obtain ⟨𝒩', h𝒩', -, hK, hU'⟩ :=
    h {x} U isCompact_singleton hU (singleton_subset_iff.2 hx)
  obtain ⟨A, hA, hxA⟩ := mem_sUnion.1 (hK rfl)
  exact ⟨A, h𝒩' hA, hxA, (subset_sUnion_of_mem hA).trans hU'⟩

/-- A countable family of sets is σ-locally finite. -/
lemma isSigma_isLocallyFiniteFamily_of_countable {𝒩 : Set (Set X)} (h : 𝒩.Countable) :
    IsSigma IsLocallyFiniteFamily 𝒩 := by
  rcases 𝒩.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ ∅, by simp, fun _ ↦ by
      simp [IsLocallyFiniteFamily, locallyFinite_of_finite]⟩
  obtain ⟨f, rfl⟩ := h.exists_eq_range hne
  refine ⟨fun n ↦ {f n}, by ext; simp [eq_comm], fun n ↦ ?_⟩
  have : Finite ({f n} : Set (Set X)) := Set.finite_singleton _ |>.to_subtype
  exact locallyFinite_of_finite _

end PiBase
