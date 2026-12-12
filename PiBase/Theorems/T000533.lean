module

public import Mathlib
public import PiBase.Properties.HasCountableNetwork

/-!
# T000533: Has a countable network ∧ Weakly locally compact ∧ $T_2$ ⇒ Second countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A compact Hausdorff space with a countable network is second countable. -/
lemma secondCountableTopology_of_compact_t2_network_aux {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {𝒩 : Set (Set X)} (hN : IsNetwork 𝒩) (hc : 𝒩.Countable) :
    SecondCountableTopology X := by
  have hnet : ∀ x, ∀ s ∈ 𝓝 x, ∃ A ∈ 𝒩, x ∈ A ∧ A ⊆ s := fun x s hs ↦ by
    obtain ⟨A, hA, hxA, hAs⟩ := hN _ isOpen_interior x (mem_interior_iff_mem_nhds.2 hs)
    exact ⟨A, hA, hxA, hAs.trans interior_subset⟩
  let P : Set (Set X × Set X) := {p | p.1 ∈ 𝒩 ∧ p.2 ∈ 𝒩 ∧ Disjoint (closure p.1) (closure p.2)}
  have : Countable P :=
    ((hc.prod hc).mono fun p (hp : p ∈ P) ↦ (⟨hp.1, hp.2.1⟩ : p ∈ 𝒩 ×ˢ 𝒩)).to_subtype
  have hsep : ∀ i : P, SeparatedNhds (closure i.1.1) (closure i.1.2) := fun i ↦
    .of_isCompact_isCompact isClosed_closure.isCompact isClosed_closure.isCompact i.2.2.2
  choose u v hu hv hAu hBv huv using hsep
  refine IsTopologicalBasis.secondCountableTopology (b := range fun F : Finset P ↦ ⋂ i ∈ F, u i)
    (isTopologicalBasis_of_isOpen_of_nhds ?_ ?_) (countable_range _)
  · rintro _ ⟨F, rfl⟩
    exact isOpen_biInter_finset fun i _ ↦ hu i
  intro x U hxU hU
  have key : ∀ y ∈ Uᶜ, ∃ i : P, x ∈ u i ∧ y ∈ v i := by
    intro y hy
    obtain ⟨s, hs, t, ht, hst⟩ := exists_nhds_disjoint_closure (ne_of_mem_of_not_mem hxU hy)
    obtain ⟨A, hA, hxA, hAs⟩ := hnet x s hs
    obtain ⟨B, hB, hyB, hBt⟩ := hnet y t ht
    refine ⟨⟨(A, B), hA, hB, hst.mono (closure_mono hAs) (closure_mono hBt)⟩, ?_, ?_⟩
    · exact hAu _ (subset_closure hxA)
    · exact hBv _ (subset_closure hyB)
  choose i hxi hyi using key
  obtain ⟨T, hT⟩ := hU.isClosed_compl.isCompact.elim_nhds_subcover' (fun y hy ↦ v (i y hy))
    fun y hy ↦ (hv _).mem_nhds (hyi y hy)
  classical
  refine ⟨_, ⟨T.image fun y : (Uᶜ : Set X) ↦ i y y.2, rfl⟩, ?_, ?_⟩
  · simp only [Finset.mem_image, mem_iInter]
    rintro _ ⟨y, -, rfl⟩
    exact hxi _ _
  · intro z hz
    by_contra hzU
    obtain ⟨y, hyT, hzy⟩ : ∃ y ∈ T, z ∈ v (i y y.2) := by simpa using hT hzU
    have hzu : z ∈ u (i y y.2) := mem_iInter₂.1 hz _ (Finset.mem_image_of_mem _ hyT)
    exact Set.disjoint_left.1 (huv _) hzu hzy

/-- Has a countable network ∧ Weakly locally compact ∧ $T_2$ ⇒ Second countable -/
@[pibase topology T000533]
theorem secondCountableTopology_of_hasCountableNetwork_of_weaklyLocallyCompactSpace_of_t2Space
    (X : Type*) [TopologicalSpace X] [HasCountableNetwork X] [WeaklyLocallyCompactSpace X]
    [T2Space X] :
    SecondCountableTopology X := by
  obtain ⟨𝒩, hN, hc⟩ := HasCountableNetwork.exists_network (X := X)
  let 𝒩' : Set (Set (OnePoint X)) := ((fun A ↦ (↑) '' A) '' 𝒩) ∪ {{OnePoint.infty}}
  have hN' : IsNetwork 𝒩' := by
    intro U hU z hz
    induction z using OnePoint.rec with
    | infty => exact ⟨_, Or.inr rfl, rfl, singleton_subset_iff.2 hz⟩
    | coe x =>
      obtain ⟨A, hA, hxA, hAU⟩ := hN _ (hU.preimage OnePoint.continuous_coe) x hz
      exact ⟨_, Or.inl ⟨A, hA, rfl⟩, mem_image_of_mem _ hxA, image_subset_iff.2 hAU⟩
  have : SecondCountableTopology (OnePoint X) :=
    secondCountableTopology_of_compact_t2_network_aux hN'
      ((hc.image _).union (countable_singleton _))
  exact OnePoint.isOpenEmbedding_coe.isEmbedding.secondCountableTopology

end PiBase
