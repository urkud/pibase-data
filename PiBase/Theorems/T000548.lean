module

public import Mathlib
public import PiBase.Properties.HereditarilyConnectedSpace

/-!
# T000548: Hyperconnected ∧ Completely normal ⇒ Hereditarily connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hyperconnected ∧ Completely normal ⇒ Hereditarily connected -/
@[pibase topology T000548]
theorem hereditarilyConnectedSpace_of_preirreducibleSpace_of_completelyNormalSpace (X : Type*)
    [TopologicalSpace X] [PreirreducibleSpace X] [CompletelyNormalSpace X] :
    HereditarilyConnectedSpace X := by
  refine ⟨fun S u v hu hv hS ⟨x, hxS, hxu⟩ ⟨y, hyS, hyv⟩ ↦ ?_⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hAv : S ∩ u ⊆ vᶜ := fun z hz hzv ↦ (eq_empty_iff_forall_notMem.1 hne) z ⟨hz.1, hz.2, hzv⟩
  have hBu : S ∩ v ⊆ uᶜ := fun z hz hzu ↦ (eq_empty_iff_forall_notMem.1 hne) z ⟨hz.1, hzu, hz.2⟩
  have h1 : Disjoint (closure (S ∩ u)) (S ∩ v) := disjoint_left.2 fun z hz hz' ↦
    (closure_minimal hAv hv.isClosed_compl) hz hz'.2
  have h2 : Disjoint (S ∩ u) (closure (S ∩ v)) := disjoint_left.2 fun z hz hz' ↦
    (closure_minimal hBu hu.isClosed_compl) hz' hz.2
  obtain ⟨s, hs, t, ht, hst⟩ :=
    Filter.disjoint_iff.1 (CompletelyNormalSpace.completely_normal h1 h2)
  obtain ⟨z, hz1, hz2⟩ := nonempty_preirreducible_inter (X := X) isOpen_interior isOpen_interior
    ⟨x, subset_interior_iff_mem_nhdsSet.2 hs ⟨hxS, hxu⟩⟩
    ⟨y, subset_interior_iff_mem_nhdsSet.2 ht ⟨hyS, hyv⟩⟩
  exact disjoint_left.1 hst (interior_subset hz1) (interior_subset hz2)

end PiBase
