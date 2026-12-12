module

public import Mathlib
public import PiBase.Properties.ExhaustibleByCompacts
public import PiBase.Properties.KCSpace

/-!
# T000427: Exhaustible by compacts ∧ KC ⇒ Paracompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Exhaustible by compacts ∧ KC ⇒ Paracompact -/
@[pibase topology T000427]
theorem paracompactSpace_of_exhaustibleByCompacts_of_kcSpace (X : Type*) [TopologicalSpace X]
    [ExhaustibleByCompacts X] [KCSpace X] :
    ParacompactSpace X := by
  -- We follow Mathlib's `refinement_of_locallyCompact_sigmaCompact_of_nhds_basis_set`,
  -- using `KCSpace` instead of `T2Space` to see that compact sets are closed.
  refine ⟨fun α s ho hc ↦ ?_⟩
  choose i hi using iUnion_eq_univ_iff.1 hc
  set K' : CompactExhaustion X := CompactExhaustion.choice X
  set K : CompactExhaustion X := K'.shiftr.shiftr
  set Kdiff := fun n ↦ K (n + 1) \ interior (K n)
  have hKcov : ∀ x, x ∈ Kdiff (K'.find x + 1) := fun x ↦ by
    simpa only [K'.find_shiftr] using
      sdiff_subset_sdiff_right interior_subset (K'.shiftr.mem_sdiff_shiftr_find x)
  have Kdiffc : ∀ n, IsCompact (Kdiff n) :=
    fun n ↦ (K.isCompact _).diff isOpen_interior
  have hKcl : ∀ n, IsClosed (K n) := fun n ↦ KCSpace.isClosed_of_isCompact _ (K.isCompact n)
  have hUo : ∀ n x, IsOpen ((K n)ᶜ ∩ s (i x)) := fun n x ↦ (hKcl n).isOpen_compl.inter (ho _)
  have : ∀ (n) (x : X), x ∈ Kdiff (n + 1) → (K n)ᶜ ∩ s (i x) ∈ 𝓝 x :=
    fun n x hx ↦ (hUo n x).mem_nhds ⟨fun hx' ↦ hx.2 <| K.subset_interior_succ _ hx', hi x⟩
  choose T hT using fun n ↦ (Kdiffc (n + 1)).elim_nhds_subcover' _ (this n)
  refine ⟨Σ n, T n, fun a ↦ (K a.1)ᶜ ∩ s (i a.2), fun a ↦ hUo _ _, ?_, ?_,
    fun a ↦ ⟨i a.2, inter_subset_right⟩⟩
  · refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
    rcases mem_iUnion₂.1 (hT _ (hKcov x)) with ⟨⟨c, hc⟩, hcT, hcx⟩
    exact ⟨⟨_, ⟨c, hc⟩, hcT⟩, hcx⟩
  · intro x
    refine
      ⟨interior (K (K'.find x + 3)),
        IsOpen.mem_nhds isOpen_interior (K.subset_interior_succ _ (hKcov x).1), ?_⟩
    have : (⋃ k ≤ K'.find x + 2, range (Sigma.mk k) : Set (Σ n, T n)).Finite :=
      (finite_le_nat _).biUnion fun k _ ↦ finite_range _
    apply this.subset
    rintro ⟨k, c, hc⟩
    simp only [mem_iUnion, mem_ofPred_eq]
    rintro ⟨x, hxB, hxK⟩
    refine ⟨k, ?_, ⟨c, hc⟩, rfl⟩
    have := hxB.1
    contrapose! this with hnk
    exact not_not.2 (K.subset hnk (interior_subset hxK))

end PiBase
