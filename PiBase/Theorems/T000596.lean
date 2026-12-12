module

public import Mathlib
public import PiBase.Properties.HasGenericPoint
public import PiBase.Properties.HomogeneousSpace

/-!
# T000596: Has a generic point ∧ Homogeneous ⇒ Indiscrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a generic point ∧ Homogeneous ⇒ Indiscrete -/
@[pibase topology T000596]
theorem indiscreteTopology_of_hasGenericPoint_of_homogeneousSpace (X : Type*) [TopologicalSpace X]
    [HasGenericPoint X] [HomogeneousSpace X] :
    IndiscreteTopology X := by
  obtain ⟨p, hp⟩ := HasGenericPoint.exists_genericPoint (X := X)
  have hd : Dense ({p} : Set X) := by rw [dense_iff_closure_eq]; exact hp
  have key : ∀ b : X, ∀ U : Set X, IsOpen U → U.Nonempty → b ∈ U := by
    intro b U hU hne
    obtain ⟨φ, hφ⟩ := HomogeneousSpace.exists_homeomorph p b
    obtain ⟨x, hx⟩ := hne
    have h1 : IsOpen (φ ⁻¹' U) := hU.preimage φ.continuous
    obtain ⟨z, hz, hz'⟩ := hd.inter_open_nonempty _ h1 ⟨φ.symm x, by simpa using hx⟩
    rw [mem_singleton_iff] at hz'
    subst hz'
    rw [← hφ]; exact hz
  refine ⟨le_antisymm le_top fun U hU => ?_⟩
  by_cases hne : U.Nonempty
  · have : U = univ := eq_univ_of_forall fun b => key b U hU hne
    subst this; exact (isOpen_top_iff _).2 (Or.inr rfl)
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne; exact (isOpen_top_iff _).2 (Or.inl rfl)

end PiBase
