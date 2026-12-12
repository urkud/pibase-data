module

public import Mathlib

/-!
# T000651: Noetherian ⇒ Locally connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Noetherian ⇒ Locally connected -/
@[pibase topology T000651]
theorem locallyConnectedSpace_of_noetherianSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] :
    LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connectedComponentIn_open]
  intro F hF x hx
  have : NoetherianSpace F := inferInstance
  rw [connectedComponentIn_eq_image hx]
  refine hF.isOpenMap_subtypeVal _ ?_
  generalize (⟨x, hx⟩ : F) = y
  have hfin := NoetherianSpace.finite_irreducibleComponents (α := F)
  rw [← isClosed_compl_iff]
  have key : (connectedComponent y)ᶜ = ⋃ S ∈ {S ∈ irreducibleComponents F |
      Disjoint S (connectedComponent y)}, S := by
    ext z
    simp only [mem_compl_iff, mem_iUnion, exists_prop]
    constructor
    · intro hz
      refine ⟨irreducibleComponent z, ⟨irreducibleComponent_mem_irreducibleComponents z, ?_⟩,
        mem_irreducibleComponent⟩
      refine disjoint_left.2 fun w hwS hwy ↦ hz ?_
      have hc := (isIrreducible_irreducibleComponent (x := z)).isConnected.isPreconnected
      have := hc.subset_connectedComponent hwS
      rw [← connectedComponent_eq hwy] at this
      exact this mem_irreducibleComponent
    · rintro ⟨S, hS, hzS⟩ hz
      exact disjoint_left.1 (show S ∈ irreducibleComponents F ∧ Disjoint S (connectedComponent y)
        from hS).2 hzS hz
  rw [key]
  have hsub : {S | S ∈ irreducibleComponents F ∧ Disjoint S (connectedComponent y)} ⊆
      irreducibleComponents F := fun S hS ↦ hS.1
  exact (hfin.subset hsub).isClosed_biUnion fun S hS ↦
    isClosed_of_mem_irreducibleComponents S (hsub hS)

end PiBase
