module

public import Mathlib
public import PiBase.Properties.HasCofiniteTopology
public import PiBase.Lemmas.Cofinite
public import PiBase.Properties.K3Space

/-!
# T000797: Has a cofinite topology ∧ ¬Finite ⇒ ¬$k_3$-space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a cofinite topology ∧ ¬Finite ⇒ ¬$k_3$-space -/
@[pibase topology T000797]
theorem not_k3Space_of_hasCofiniteTopology_of_not_finite (X : Type*) [TopologicalSpace X]
    [HasCofiniteTopology X] (h : ¬Finite X) :
    ¬K3Space X := by
  have : Infinite X := not_finite_iff_infinite.1 h
  have := HasCofiniteTopology.t1Space X
  obtain ⟨e⟩ : Nonempty (X ⊕ X ≃ X) := by
    rw [← Cardinal.eq]
    exact Cardinal.add_eq_self (Cardinal.aleph0_le_mk X)
  intro hk
  let s : Set X := range (e ∘ Sum.inl)
  have hs : IsOpen s := by
    refine hk.isCoherentWith.isOpen_of_forall_induced s fun K ⟨_, hT2⟩ => ?_
    have hfin : K.Finite := HasCofiniteTopology.finite_of_t2Space K
    have : Finite K := hfin.to_subtype
    exact isOpen_discrete _
  rcases HasCofiniteTopology.isOpen_iff'.1 hs with h0 | h0
  · exact (range_nonempty _).ne_empty h0
  · refine (infinite_range_of_injective (e.injective.comp Sum.inr_injective)).mono ?_ h0
    rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
    exact Sum.inl_ne_inr (e.injective hz)

end PiBase
